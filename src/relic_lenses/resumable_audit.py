"""Cryptographically model-bound exact-dyadic resumable RELIC trajectory auditor (`resumable_audit.py`).

Pure Python stdlib (`fractions`, `struct`, `hashlib`, `json`, `math`, `sys`), `-I -P -B -O`-safe
(`0` bare `assert`s, `0` `.limit_denominator` calls, `0` float64 accumulation drift).

Enforces **Exact Dyadic Resumption Equivalence**:
  - Every finite IEEE-754 `binary64` trajectory sample and strictly positive `base_margin` is
    converted directly via exact dyadic `Fraction(float(v))` (rejecting `NaN`/`Inf`/booleans
    fail-closed with `ValueError`) and bound via big-endian IEEE-754 `binary64` words inside
    `model_sha256`.
  - All running accumulators (`pos_writer_sum`, `neg_writer_sum`, `peak_score`, `trough_score`,
    `last_score`) accumulate in exact dyadic `Fraction`; checkpoints serialize exact rational
    strings (`"num/den"` or `"0"`) bound into `checkpoint_sha256` and independently replayed in
    exact `Fraction` on resume.
  - Final results certify `certificate_status = "exact"` ONLY when exact reconstruction error
    `abs((init_q + (pos_q - neg_q)) - last_q) == Fraction(0, 1)` (`exact_reconstruct_err_exact == "0"`),
    and emit safe finite `float64` previews (`None` + `float64_writer_sum_overflow = True` whenever
    an intermediate writer sum exceeds `DBL_MAX`, with `0` `NaN`/`Inf` emitted anywhere).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
import struct
import sys
from typing import Any, Mapping, Sequence

_DBL_MAX_FRAC = Fraction(sys.float_info.max)


def _f64_checked(val: Any, name: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"Expected finite int/float for {name}, got {type(val).__name__}")
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError(f"Non-finite IEEE-754 float for {name}: {val!r}")
    return fv


def _f64_word(val: float) -> str:
    v = 0.0 if val == 0.0 else float(val)
    return struct.pack(">d", v).hex()


def _safe_f64_preview(q_val: Fraction) -> tuple[float | None, bool]:
    if abs(q_val) > _DBL_MAX_FRAC:
        return None, True
    fv = float(q_val)
    if not math.isfinite(fv):
        return None, True
    return (0.0 if fv == 0.0 else fv), False


def _parse_exact_str(raw: Any, name: str) -> Fraction:
    if not isinstance(raw, str) or not raw or raw != raw.strip():
        raise ValueError(f"Malformed exact rational string for {name}: {raw!r}")
    try:
        parsed = Fraction(raw)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"Invalid exact rational string for {name}: {raw!r}") from exc
    if str(parsed) != raw:
        raise ValueError(f"Non-canonical exact rational string for {name}: {raw!r} != {str(parsed)!r}")
    return parsed


def trajectory_model_digest(score_series: Sequence[float], base_margin: float) -> str:
    """Canonical SHA-256 over exact IEEE-754 binary64 words of `score_series` and `base_margin`."""
    if len(score_series) < 1:
        raise ValueError("score_series must be non-empty")
    bm = _f64_checked(base_margin, "base_margin")
    if bm <= 0.0:
        raise ValueError(f"base_margin must be strictly positive, got {bm}")
    words = [_f64_word(_f64_checked(v, f"score_series[{i}]")) for i, v in enumerate(score_series)]
    payload = {
        "schema": "relic_trajectory_model/v2",
        "base_margin_f64": _f64_word(bm),
        "n_steps": len(words),
        "scores_f64": words,
    }
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def _checkpoint_digest(
    model_sha256: str,
    cursor: int,
    total_steps: int,
    pos_sum_q: Fraction,
    neg_sum_q: Fraction,
    peak_q: Fraction,
    trough_q: Fraction,
    last_q: Fraction,
) -> str:
    payload = {
        "schema": "relic_trajectory_checkpoint/v2",
        "model_sha256": model_sha256,
        "cursor": int(cursor),
        "total_steps": int(total_steps),
        "pos_writer_sum_exact": str(pos_sum_q),
        "neg_writer_sum_exact": str(neg_sum_q),
        "peak_score_exact": str(peak_q),
        "trough_score_exact": str(trough_q),
        "last_score_exact": str(last_q),
    }
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def audit_relic_trajectory_resumable(
    score_series: Sequence[float],
    *,
    base_margin: float = 0.25,
    resume: Mapping[str, Any] | None = None,
    stop_after_steps: int | None = None,
    stop_after: int | None = None,
) -> dict[str, Any]:
    """Audit a countervailing writer trajectory in exact dyadic `Fraction` with word-bound resumption."""
    if len(score_series) < 1:
        raise ValueError("score_series must be non-empty")
    bm = _f64_checked(base_margin, "base_margin")
    if bm <= 0.0:
        raise ValueError(f"base_margin must be strictly positive, got {bm}")

    if stop_after_steps is not None and stop_after is not None and stop_after_steps != stop_after:
        raise ValueError(f"Conflicting stop_after_steps={stop_after_steps} and stop_after={stop_after}")
    effective_stop = stop_after_steps if stop_after_steps is not None else stop_after
    if effective_stop is not None and (
        isinstance(effective_stop, bool) or not isinstance(effective_stop, int) or effective_stop < 1
    ):
        raise ValueError("stop_after_steps / stop_after must be a positive integer")

    arr_f = [_f64_checked(v, f"score_series[{i}]") for i, v in enumerate(score_series)]
    arr_q = [Fraction(v) for v in arr_f]
    bm_q = Fraction(bm)
    n = len(arr_q)
    model_sha = trajectory_model_digest(arr_f, bm)

    cursor = 1
    init_q = arr_q[0]
    pos_sum_q = Fraction(0, 1)
    neg_sum_q = Fraction(0, 1)
    peak_q = init_q
    trough_q = init_q
    last_q = init_q

    if resume is not None:
        if not isinstance(resume, Mapping):
            raise ValueError("resume checkpoint must be a Mapping")
        if resume.get("status") != "CHECKPOINT":
            raise ValueError(f"Expected CHECKPOINT status for resume, got {resume.get('status')!r}")
        if resume.get("model_sha256") != model_sha:
            raise ValueError("Checkpoint model_sha256 mismatch: trajectory or base_margin mutated since checkpoint")
        r_cursor = resume.get("cursor")
        r_total = resume.get("total_steps")
        if (
            isinstance(r_cursor, bool)
            or not isinstance(r_cursor, int)
            or not (1 <= r_cursor <= n)
            or r_total != n
        ):
            raise ValueError("Malformed trajectory checkpoint cursor or total_steps")
        r_pos_q = _parse_exact_str(resume.get("pos_writer_sum_exact"), "resume.pos_writer_sum_exact")
        r_neg_q = _parse_exact_str(resume.get("neg_writer_sum_exact"), "resume.neg_writer_sum_exact")
        r_peak_q = _parse_exact_str(resume.get("peak_score_exact"), "resume.peak_score_exact")
        r_trough_q = _parse_exact_str(resume.get("trough_score_exact"), "resume.trough_score_exact")
        r_last_q = _parse_exact_str(resume.get("last_score_exact"), "resume.last_score_exact")
        exp_ckpt = _checkpoint_digest(model_sha, r_cursor, n, r_pos_q, r_neg_q, r_peak_q, r_trough_q, r_last_q)
        if resume.get("checkpoint_sha256") != exp_ckpt:
            raise ValueError("Checkpoint checkpoint_sha256 mismatch: forged or tampered checkpoint")

        # Independent exact dyadic Fraction replay of steps 1..r_cursor
        rep_pos_q = Fraction(0, 1)
        rep_neg_q = Fraction(0, 1)
        rep_peak_q = arr_q[0]
        rep_trough_q = arr_q[0]
        rep_last_q = arr_q[0]
        for idx in range(1, r_cursor):
            dq = arr_q[idx] - arr_q[idx - 1]
            if dq >= Fraction(0, 1):
                rep_pos_q += dq
            else:
                rep_neg_q += -dq
            if arr_q[idx] > rep_peak_q:
                rep_peak_q = arr_q[idx]
            if arr_q[idx] < rep_trough_q:
                rep_trough_q = arr_q[idx]
            rep_last_q = arr_q[idx]
        if (
            rep_pos_q != r_pos_q
            or rep_neg_q != r_neg_q
            or rep_peak_q != r_peak_q
            or rep_trough_q != r_trough_q
            or rep_last_q != r_last_q
        ):
            raise ValueError("Checkpoint accumulators failed independent exact dyadic Fraction replay")

        # Reject tampering of float preview fields in checkpoint as well
        exp_pos_f, _ = _safe_f64_preview(rep_pos_q)
        exp_neg_f, _ = _safe_f64_preview(rep_neg_q)
        if resume.get("pos_writer_sum") != exp_pos_f or resume.get("neg_writer_sum") != exp_neg_f:
            raise ValueError("Checkpoint float64 preview fields disagree with exact accumulators")

        cursor = r_cursor
        pos_sum_q = r_pos_q
        neg_sum_q = r_neg_q
        peak_q = r_peak_q
        trough_q = r_trough_q
        last_q = r_last_q

    steps_this_call = 0
    while cursor < n:
        dq = arr_q[cursor] - arr_q[cursor - 1]
        if dq >= Fraction(0, 1):
            pos_sum_q += dq
        else:
            neg_sum_q += -dq
        if arr_q[cursor] > peak_q:
            peak_q = arr_q[cursor]
        if arr_q[cursor] < trough_q:
            trough_q = arr_q[cursor]
        last_q = arr_q[cursor]
        cursor += 1
        steps_this_call += 1
        if effective_stop is not None and steps_this_call >= effective_stop and cursor < n:
            ckpt_sha = _checkpoint_digest(model_sha, cursor, n, pos_sum_q, neg_sum_q, peak_q, trough_q, last_q)
            pos_f, ov_p = _safe_f64_preview(pos_sum_q)
            neg_f, ov_n = _safe_f64_preview(neg_sum_q)
            pk_f, _ = _safe_f64_preview(peak_q)
            tr_f, _ = _safe_f64_preview(trough_q)
            ls_f, _ = _safe_f64_preview(last_q)
            ckpt = {
                "status": "CHECKPOINT",
                "certificate_status": "bounded_incomplete",
                "truncation_reasons": [f"checkpoint_paused:cursor={cursor}/{n}"],
                "model_sha256": model_sha,
                "checkpoint_sha256": ckpt_sha,
                "cursor": cursor,
                "total_steps": n,
                "pos_writer_sum": pos_f,
                "neg_writer_sum": neg_f,
                "peak_score": pk_f,
                "trough_score": tr_f,
                "last_score": ls_f,
                "pos_writer_sum_exact": str(pos_sum_q),
                "neg_writer_sum_exact": str(neg_sum_q),
                "peak_score_exact": str(peak_q),
                "trough_score_exact": str(trough_q),
                "last_score_exact": str(last_q),
                "float64_writer_sum_overflow": bool(ov_p or ov_n),
            }
            return {**ckpt, "checkpoint": ckpt}

    net_delta_q = pos_sum_q - neg_sum_q
    cancelled_q = pos_sum_q if pos_sum_q <= neg_sum_q else neg_sum_q
    recon_err_q = abs((init_q + net_delta_q) - last_q)
    if recon_err_q != Fraction(0, 1):
        raise RuntimeError(f"Exact dyadic reconstruction invariant violated: recon_err_q={recon_err_q}")

    frag_lo_q = bm_q / (bm_q + Fraction(2, 1) * cancelled_q)
    frag_width_q = Fraction(1, 1) - frag_lo_q

    pos_f, ov_pos = _safe_f64_preview(pos_sum_q)
    neg_f, ov_neg = _safe_f64_preview(neg_sum_q)
    can_f, ov_can = _safe_f64_preview(cancelled_q)
    net_f, ov_net = _safe_f64_preview(net_delta_q)
    frag_lo_f, _ = _safe_f64_preview(frag_lo_q)
    frag_w_f, _ = _safe_f64_preview(frag_width_q)
    init_f, _ = _safe_f64_preview(init_q)
    last_f, _ = _safe_f64_preview(last_q)
    peak_f, _ = _safe_f64_preview(peak_q)
    trough_f, _ = _safe_f64_preview(trough_q)

    res_basis = {
        "schema": "relic_trajectory_result/v2",
        "model_sha256": model_sha,
        "initial_score_exact": str(init_q),
        "final_score_exact": str(last_q),
        "pos_writer_sum_exact": str(pos_sum_q),
        "neg_writer_sum_exact": str(neg_sum_q),
        "net_delta_exact": str(net_delta_q),
        "cancelled_opposition_exact": str(cancelled_q),
        "fragility_window_lo_exact": str(frag_lo_q),
        "fragility_window_width_exact": str(frag_width_q),
        "exact_reconstruct_err_exact": str(recon_err_q),
    }
    return {
        "status": "COMPLETE",
        "certificate_status": "exact",
        "truncation_reasons": [],
        "model_sha256": model_sha,
        "n_steps": n,
        "initial_score": init_f,
        "final_score": last_f,
        "pos_writer_sum": pos_f,
        "neg_writer_sum": neg_f,
        "net_delta": net_f,
        "cancelled_opposition": can_f,
        "peak_score": peak_f,
        "trough_score": trough_f,
        "fragility_window_lo": frag_lo_f,
        "fragility_window_width": frag_w_f,
        "exact_reconstruct_err": 0.0,
        "float64_writer_sum_overflow": bool(ov_pos or ov_neg or ov_can or ov_net),
        "initial_score_exact": str(init_q),
        "final_score_exact": str(last_q),
        "pos_writer_sum_exact": str(pos_sum_q),
        "neg_writer_sum_exact": str(neg_sum_q),
        "net_delta_exact": str(net_delta_q),
        "cancelled_opposition_exact": str(cancelled_q),
        "fragility_window_lo_exact": str(frag_lo_q),
        "fragility_window_width_exact": str(frag_width_q),
        "exact_reconstruct_err_exact": str(recon_err_q),
        "result_sha256": hashlib.sha256(
            json.dumps(res_basis, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest(),
    }


__all__ = [
    "trajectory_model_digest",
    "audit_relic_trajectory_resumable",
]
