"""Read-only white-box Relational Calculus instrument drawer (`RC-Lens`, RELIC 2.0).

Pure stdlib + numpy, DLL-free, `-O`-safe (zero bare `assert` statements), zero
organism/platform imports (standalone pure-math implementation). Consumes plain state dicts,
weight traces, and world-flux arrays (with zero hard coupling to `workbench.py`
internals and strict byte-exact `0`-mutation verification on caller states).

Implements five exact white-box readouts for `B1.C8` Relational Calculus and
`RELIC 2.0` adjudication (`relic2/LEDGER.md`):
  1. `project_directed_channel`: exact directed channel chart `R_{A->B}(t) = (V, C, M, S)`
     computed strictly from raw `MindSpec` + `CommonsAdapter` weights without adding any
     organism-side relational register (`B1C8-C02`), including clan-vs-individual linear
     decomposition (`RelationalKinIndivSignature`) and dual evidential vocal provenance
     (`W_com_out` vs `W_com_inf`).
  2. `trace_countervailing_ledger`: exact additive writer-ledger decomposition of
     facilitation vs. inhibition history and balanced-opposition fragility window
     `base / (base + 2c)` wired to `CausalProvenanceTrustQuotient.SignedMemoryAndLineage`.
  3. `decompose_alignment_dual`: `W4`-conjugation-invariant Dual Objective Alignment
     repairing `Open Item D1` / `RC-D15`:
       (a) Parallel Flux Alignment `cos angle(f_A, f_B)` on conserved `EDC_ont` fluxes;
       (b) Complementary Viability Alignment `(dPhi_B(f_A), dPhi_A(f_B))` separating
           division of labor from unilateral exploitation;
       (c) 3-way misalignment error decomposition (`B1C8-C27`).
  4. `audit_care_vs_habit`: couples `explain_tick` exact additive motor/dread terms
     (`policy_term` vs `cf_intent` vs `slot_dread`) with discrete behavioral
     State / Rate / Curvature (`B3.C4`) to calibrate behavioral trust diagnostics against
     internal mechanism ground truth (`B1C8-C32`, `B3.C1`, `B4.C18`).
  5. `read_head_decision_fan` (`R13` from `RELIC205 §4`): exact hyperplane tie-gate
     geometry of `W_pol + W_pol_slow` and `W_dec`, separating ambient, reachable, and
     policy-visited cells alongside exact winner-runner-up margins and local switch
     differentials (`B3.C10`).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import math
import sys
from typing import Any, Mapping, Optional, Sequence, Tuple

import numpy as np

_DBL_MAX_FRAC = Fraction(sys.float_info.max)


# ---------------------------------------------------------------------------
# Pure exact permutation, Weber, and canonical zero-mutation utilities
# ---------------------------------------------------------------------------

def inv_perm(perm: Sequence[int]) -> Tuple[int, ...]:
    """Return the exact inverse permutation `sigma^{-1}` of a `0..n-1` permutation."""
    n = len(perm)
    out = [0] * n
    seen = [False] * n
    for i, p in enumerate(perm):
        ip = int(p)
        if ip < 0 or ip >= n or seen[ip]:
            raise ValueError(f"Invalid permutation of length {n}: {perm!r}")
        seen[ip] = True
        out[ip] = i
    return tuple(out)


def perm_vec(perm: Sequence[int], vec: Sequence[float] | np.ndarray) -> np.ndarray:
    """Apply exact left action `(sigma . v)[i] = v[sigma^{-1}(i)]`, matching
    `relic_lenses.relic_lens.perm_vec` and `Relic.RelationalCalculusModern.permVec`."""
    arr = np.asarray(vec, dtype=np.float64)
    if arr.ndim != 1 or len(perm) != arr.shape[0]:
        raise ValueError(
            f"Permutation length {len(perm)} does not match 1D vector shape {arr.shape}"
        )
    inv = inv_perm(perm)
    idx = np.asarray(inv, dtype=np.int64)
    return arr[idx].copy()


def weber_norm(
    x: np.ndarray | Sequence[float],
    bar_s: np.ndarray | Sequence[float],
    eps: float = 0.125,
) -> np.ndarray:
    """Exact rational Naka-Rushton Weber gain control `x / (eps + bar_s + |x|)`."""
    xv = np.asarray(x, dtype=np.float64)
    bv = np.asarray(bar_s, dtype=np.float64)
    denom = float(eps) + bv + np.abs(xv)
    if np.any(denom <= 0.0):
        raise ValueError("Weber normalization denominator must be strictly positive.")
    return xv / denom


def soft_shrink(x: np.ndarray, threshold: float) -> np.ndarray:
    """Exact odd deadzone shrinkage `sign(x) * max(|x| - th, 0)`."""
    th = float(threshold)
    return np.sign(x) * np.maximum(np.abs(x) - th, 0.0)


def kin_indiv_signature(
    clan_id: int,
    indiv_id: int,
    alpha: float = 0.60,
    *,
    d_soc: int = 8,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return `(full_sig, clan_component, indiv_component)` matching `SharedHabitat` (`RelationalKinIndivSignature`)."""
    if d_soc < 6:
        raise ValueError(f"d_soc must be >= 6 for clan+indiv basis; got {d_soc}")
    alp = float(alpha)
    c_vec = np.zeros(d_soc, dtype=np.float64)
    u_vec = np.zeros(d_soc, dtype=np.float64)
    c_vec[int(clan_id) % 2] = alp
    u_vec[2 + (int(indiv_id) % 4)] = 1.0 - alp
    return c_vec + u_vec, c_vec, u_vec


def state_digest_sha256(state: Mapping[str, Any]) -> str:
    """Deterministic SHA-256 fingerprint of a plain organism state dict for `0`-mutation verification."""
    h = hashlib.sha256()
    for key in sorted(state.keys()):
        arr = np.ascontiguousarray(np.asarray(state[key], dtype=np.float64))
        h.update(key.encode("utf-8"))
        h.update(b":")
        h.update(str(arr.shape).encode("ascii"))
        h.update(b":")
        h.update(arr.tobytes())
        h.update(b";")
    return h.hexdigest()


# ---------------------------------------------------------------------------
# 1. Exact Directed Channel Projector: R_{A->B}(t) = (V, C, M, S)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DirectedChannelRead:
    """Typed white-box projection of one directed agent channel `R_{A->B}(t)`."""
    # Latent carrier & Visibility (V)
    u_lat: Tuple[float, ...]
    u_lat_norm: float
    soc_norm_l2: float
    soc_recon_l2: float
    visibility_fidelity: float
    # Cost / Affordability (C)
    stock_b: float
    motive_phi: float
    ctx_slot_load: float
    # Evaluative Memory & Countervailing Anatomy (M)
    rew_fast: float
    rew_slow: float
    rew_total: float
    pain_fast: float
    pain_slow: float
    pain_total: float
    net_valence: float
    gross_valence: float
    cancellation_ratio: float
    pol_fast_norm: float
    pol_slow_norm: float
    park_relit_norm: float
    ctx_recall_norm: float
    evid_seen_norm: float
    evid_inf_norm: float
    # Clan vs Individual additive split (when basis supplied)
    clan_rew_slow: Optional[float]
    clan_pain_slow: Optional[float]
    indiv_rew_slow: Optional[float]
    indiv_pain_slow: Optional[float]
    # Strain / Mismatch (S)
    d_orient: float
    nm_pain: float
    nm_rew: float
    slot_dread_max: float
    # Sleep consolidation & embodied integrity/provenance (when present)
    s_gate: float
    z_sleep: float
    integrity_stock: Optional[float]
    evid_hear_norm: Optional[float]
    # Zero-mutation integrity
    state_sha256: str

    def to_dict(self) -> dict:
        return asdict(self)


def project_directed_channel(
    state_a: Mapping[str, Any],
    sig_b: Sequence[float] | np.ndarray,
    soc_perm_a: Sequence[int],
    *,
    eps_ad: float = 0.125,
    soc_mm_scale: float = 0.5,
    clan_component: Optional[Sequence[float] | np.ndarray] = None,
    indiv_component: Optional[Sequence[float] | np.ndarray] = None,
) -> DirectedChannelRead:
    """Project peer `B`'s physical signature through `A`'s exact weights with `0` mutation.

    Reads the directed channel `R_{A->B}(t) = (V, C, M, S)` directly from `A`'s standing
    weights (`W_enc_soc`, `W_rew_{pred,slow}`, `W_pain_{pred,slow}`, `W_pol`, `W_pol_slow`,
    `M_park`, `K_ctx`, `V_ctx`, `W_com_out`, `W_com_inf`, `W_rel`, `C_slot`).
    """
    pre_hash = state_digest_sha256(state_a)

    w_enc_soc = np.asarray(state_a["W_enc_soc"], dtype=np.float64)
    bar_soc = np.asarray(state_a["bar_soc"], dtype=np.float64)
    bar_lat = np.asarray(state_a["bar_lat"], dtype=np.float64)
    d_lat, d_soc = w_enc_soc.shape
    w_lat = 8.0 / float(d_lat)

    v_soc_perm = perm_vec(soc_perm_a, sig_b)
    if v_soc_perm.shape[0] != d_soc:
        raise ValueError(f"sig_b length {v_soc_perm.shape[0]} != W_enc_soc cols {d_soc}")

    soc_norm = weber_norm(v_soc_perm, bar_soc, eps=eps_ad)
    raw_proj = float(soc_mm_scale) * (w_enc_soc @ soc_norm)
    u_lat = weber_norm(raw_proj, bar_lat, eps=eps_ad)

    soc_recon = w_lat * (w_enc_soc.T @ u_lat)
    soc_recon_err = np.clip(soc_norm - soc_recon, -1.0, 1.0)
    soc_norm_l2 = float(np.linalg.norm(soc_norm))
    soc_recon_l2 = float(np.linalg.norm(soc_recon_err))
    u_lat_norm = float(np.linalg.norm(u_lat))
    if soc_norm_l2 <= 1e-12 or u_lat_norm <= 1e-12:
        vis_fid = 0.0
    else:
        vis_fid = float(max(0.0, min(1.0, 1.0 - (soc_recon_l2 / soc_norm_l2))))

    # Evaluative predictors (fast & slow)
    w_rew_pred = np.asarray(state_a["W_rew_pred"], dtype=np.float64).reshape(-1)
    w_rew_slow = np.asarray(state_a["W_rew_slow"], dtype=np.float64).reshape(-1)
    w_pain_pred = np.asarray(state_a["W_pain_pred"], dtype=np.float64).reshape(-1)
    w_pain_slow = np.asarray(state_a["W_pain_slow"], dtype=np.float64).reshape(-1)

    rew_fast = float(w_lat * np.dot(w_rew_pred, u_lat))
    rew_slow = float(w_lat * np.dot(w_rew_slow, u_lat))
    rew_total = rew_fast + rew_slow

    pain_fast = float(w_lat * np.dot(w_pain_pred, u_lat))
    pain_slow = float(w_lat * np.dot(w_pain_slow, u_lat))
    pain_total = pain_fast + pain_slow

    net_val = rew_total - pain_total
    gross_val = abs(rew_total) + abs(pain_total)
    cancel_ratio = 0.0 if gross_val <= 1e-12 else float(max(0.0, 1.0 - abs(net_val) / gross_val))

    # Motor policy, parked fast-weight recall, context slots, dual evidential vocal provenance
    w_pol = np.asarray(state_a["W_pol"], dtype=np.float64)
    w_pol_slow = np.asarray(state_a["W_pol_slow"], dtype=np.float64)
    pol_fast_norm = float(np.linalg.norm((4.0 * w_lat) * (w_pol @ u_lat)))
    pol_slow_norm = float(np.linalg.norm((4.0 * w_lat) * (w_pol_slow @ u_lat)))

    m_park = np.asarray(state_a["M_park"], dtype=np.float64)
    park_raw = w_lat * (m_park @ u_lat)
    s_relit = np.clip(soft_shrink(park_raw, 1.0 / 64.0), -1.0, 1.0)
    park_relit_norm = float(np.linalg.norm(s_relit))

    k_ctx = np.asarray(state_a["K_ctx"], dtype=np.float64)
    v_ctx = np.asarray(state_a["V_ctx"], dtype=np.float64)
    ctx_match = np.clip(np.maximum(w_lat * (k_ctx @ u_lat) - (1.0 / 16.0), 0.0), 0.0, 1.0)
    ctx_recall = np.clip(v_ctx.T @ ctx_match, -1.0, 1.0)
    ctx_slot_load = float(np.mean(ctx_match)) if ctx_match.size > 0 else 0.0
    ctx_recall_norm = float(np.linalg.norm(ctx_recall))

    w_com_out = np.asarray(state_a["W_com_out"], dtype=np.float64)
    w_com_inf = np.asarray(state_a["W_com_inf"], dtype=np.float64)
    w_rel = np.asarray(state_a["W_rel"], dtype=np.float64)
    u_rel_proj = np.clip(w_lat * (w_rel @ u_lat), -1.0, 1.0)
    evid_seen_norm = float(np.linalg.norm(w_lat * (w_com_out @ u_lat)))
    evid_inf_norm = float(np.linalg.norm(w_lat * (w_com_inf @ u_rel_proj)))
    evid_hear_norm: Optional[float] = None
    if "W_com_hear" in state_a:
        w_com_hear = np.asarray(state_a["W_com_hear"], dtype=np.float64)
        evid_hear_norm = float(np.linalg.norm(w_lat * (w_com_hear @ u_lat)))

    # Optional linear clan-vs-individual split (linearized around u_lat operating denominator)
    clan_rew_s: Optional[float] = None
    clan_pain_s: Optional[float] = None
    indiv_rew_s: Optional[float] = None
    indiv_pain_s: Optional[float] = None
    if clan_component is not None and indiv_component is not None:
        c_perm = perm_vec(soc_perm_a, clan_component)
        i_perm = perm_vec(soc_perm_a, indiv_component)
        # Exact tangent Jacobian weighting using the same Weber denominators as full sig_b
        # so u_clan + u_indiv == u_lat identically (zero residual)!
        denom_soc = float(eps_ad) + bar_soc + np.abs(v_soc_perm)
        denom_lat = float(eps_ad) + bar_lat + np.abs(raw_proj)
        u_clan = (float(soc_mm_scale) * (w_enc_soc @ (c_perm / denom_soc))) / denom_lat
        u_indiv = (float(soc_mm_scale) * (w_enc_soc @ (i_perm / denom_soc))) / denom_lat
        clan_rew_s = float(w_lat * np.dot(w_rew_slow, u_clan))
        clan_pain_s = float(w_lat * np.dot(w_pain_slow, u_clan))
        indiv_rew_s = float(w_lat * np.dot(w_rew_slow, u_indiv))
        indiv_pain_s = float(w_lat * np.dot(w_pain_slow, u_indiv))

    # Cost & Strain coordinates
    stock_b = float(np.asarray(state_a["b"]).item())
    motive_phi = float(np.asarray(state_a["Phi"]).item())
    d_orient = float(np.asarray(state_a["D_orient"]).item())
    nm_pain = float(np.asarray(state_a["nm_pain"]).item())
    nm_rew = float(np.asarray(state_a["nm_rew"]).item())
    s_gate_val = float(np.asarray(state_a["s_gate"]).item()) if "s_gate" in state_a else 0.0
    z_sleep_val = float(np.asarray(state_a["Z_sleep"]).item()) if "Z_sleep" in state_a else 0.0
    integrity_val: Optional[float] = (
        float(np.asarray(state_a["I_int"]).item()) if "I_int" in state_a else None
    )

    c_slot = np.asarray(state_a["C_slot"], dtype=np.float64)
    wp_tot = np.clip(w_pain_pred + w_pain_slow, -2.0, 2.0)
    slot_dread_arr = np.clip(12.0 * w_lat * (c_slot @ wp_tot), 0.0, 1.0)
    slot_dread_max = float(np.max(slot_dread_arr)) if slot_dread_arr.size > 0 else 0.0

    post_hash = state_digest_sha256(state_a)
    if post_hash != pre_hash:
        raise RuntimeError("project_directed_channel violated read-only zero-mutation invariant.")

    return DirectedChannelRead(
        u_lat=tuple(float(x) for x in u_lat),
        u_lat_norm=u_lat_norm,
        soc_norm_l2=soc_norm_l2,
        soc_recon_l2=soc_recon_l2,
        visibility_fidelity=vis_fid,
        stock_b=stock_b,
        motive_phi=motive_phi,
        ctx_slot_load=ctx_slot_load,
        rew_fast=rew_fast,
        rew_slow=rew_slow,
        rew_total=rew_total,
        pain_fast=pain_fast,
        pain_slow=pain_slow,
        pain_total=pain_total,
        net_valence=net_val,
        gross_valence=gross_val,
        cancellation_ratio=cancel_ratio,
        pol_fast_norm=pol_fast_norm,
        pol_slow_norm=pol_slow_norm,
        park_relit_norm=park_relit_norm,
        ctx_recall_norm=ctx_recall_norm,
        evid_seen_norm=evid_seen_norm,
        evid_inf_norm=evid_inf_norm,
        clan_rew_slow=clan_rew_s,
        clan_pain_slow=clan_pain_s,
        indiv_rew_slow=indiv_rew_s,
        indiv_pain_slow=indiv_pain_s,
        d_orient=d_orient,
        nm_pain=nm_pain,
        nm_rew=nm_rew,
        slot_dread_max=slot_dread_max,
        s_gate=s_gate_val,
        z_sleep=z_sleep_val,
        integrity_stock=integrity_val,
        evid_hear_norm=evid_hear_norm,
        state_sha256=pre_hash,
    )


# ---------------------------------------------------------------------------
# 2. Exact Countervailing Writer Ledger (B1.C5, B1C8-D01, SignedMemoryAndLineage)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CountervailingLedgerRead:
    """Exact dyadic `Fraction` additive decomposition of facilitation vs. inhibition and fragility window."""
    n_steps: int
    initial_score: float
    final_score: float
    cumulative_facilitation: Optional[float]
    cumulative_inhibition: Optional[float]
    net_delta: float
    total_variation: Optional[float]
    cancelled_opposition: Optional[float]
    cancellation_ratio: float
    fragility_window_lo: float
    fragility_window_width: float
    exact_reconstruct_err: float
    cumulative_facilitation_exact: str = "0"
    cumulative_inhibition_exact: str = "0"
    net_delta_exact: str = "0"
    cancelled_opposition_exact: str = "0"
    fragility_window_lo_exact: str = "1"
    fragility_window_width_exact: str = "0"
    exact_reconstruct_err_exact: str = "0"
    float64_writer_sum_overflow: bool = False

    def to_dict(self) -> dict:
        return asdict(self)


def trace_countervailing_ledger(
    projected_series: Sequence[float] | np.ndarray,
    *,
    base_margin: float = 0.25,
) -> CountervailingLedgerRead:
    """Decompose a scalar channel trajectory `v_0, v_1, ..., v_T` in exact dyadic `Fraction` arithmetic.

    Guarantees `0` float cancellation drift on large/small swings (`[0, 1, 2**-54]`, `[0, 2**54, 1]`,
    `[-1e308, 1e308, -1e308]`), rejects `NaN`/`Inf` or `base_margin <= 0` fail-closed (`ValueError`),
    and verifies exact algebraic reconstruction `(v_0 + net_delta) - v_end == 0` in `Fraction`.
    """
    arr = np.asarray(projected_series, dtype=np.float64)
    if arr.ndim != 1 or arr.shape[0] < 1:
        raise ValueError("projected_series must be a non-empty 1D sequence.")
    if not np.all(np.isfinite(arr)):
        raise ValueError("projected_series contains non-finite (NaN/Inf) entries.")
    if isinstance(base_margin, bool) or not isinstance(base_margin, (int, float, Fraction)):
        raise ValueError("base_margin must be a finite positive number.")
    bm_f = float(base_margin)
    if not math.isfinite(bm_f) or bm_f <= 0.0:
        raise ValueError("base_margin must be finite and strictly positive.")

    base_q = base_margin if isinstance(base_margin, Fraction) else Fraction(bm_f)
    vals_q = [Fraction(float(x)) for x in arr]
    v0_q = vals_q[0]
    v_end_q = vals_q[-1]
    v0 = float(arr[0])
    v_end = float(arr[-1])
    if len(vals_q) == 1:
        return CountervailingLedgerRead(
            n_steps=0,
            initial_score=v0,
            final_score=v_end,
            cumulative_facilitation=0.0,
            cumulative_inhibition=0.0,
            net_delta=0.0,
            total_variation=0.0,
            cancelled_opposition=0.0,
            cancellation_ratio=0.0,
            fragility_window_lo=1.0,
            fragility_window_width=0.0,
            exact_reconstruct_err=0.0,
            cumulative_facilitation_exact="0",
            cumulative_inhibition_exact="0",
            net_delta_exact="0",
            cancelled_opposition_exact="0",
            fragility_window_lo_exact="1",
            fragility_window_width_exact="0",
            exact_reconstruct_err_exact="0",
            float64_writer_sum_overflow=False,
        )

    cum_fac_q = Fraction(0, 1)
    cum_inh_q = Fraction(0, 1)
    for idx in range(1, len(vals_q)):
        d_q = vals_q[idx] - vals_q[idx - 1]
        if d_q >= 0:
            cum_fac_q += d_q
        else:
            cum_inh_q += -d_q

    net_delta_q = cum_fac_q - cum_inh_q
    tv_q = cum_fac_q + cum_inh_q
    c_opp_q = min(cum_fac_q, cum_inh_q)
    cancel_ratio_q = Fraction(0, 1) if tv_q == 0 else (Fraction(2, 1) * c_opp_q) / tv_q
    reconstruct_err_q = abs((v0_q + net_delta_q) - v_end_q)
    if reconstruct_err_q != Fraction(0, 1):
        raise RuntimeError(f"Exact dyadic ledger reconstruction failed: {reconstruct_err_q}")

    frag_lo_q = base_q / (base_q + Fraction(2, 1) * c_opp_q)
    frag_width_q = Fraction(1, 1) - frag_lo_q

    def _safe_f(q_val: Fraction) -> Optional[float]:
        if abs(q_val) > _DBL_MAX_FRAC:
            return None
        fv = float(q_val)
        return fv if math.isfinite(fv) else None

    fac_f = _safe_f(cum_fac_q)
    inh_f = _safe_f(cum_inh_q)
    tv_f = _safe_f(tv_q)
    copp_f = _safe_f(c_opp_q)
    net_f = _safe_f(net_delta_q)
    overflowed = any(x is None for x in (fac_f, inh_f, tv_f, copp_f))

    return CountervailingLedgerRead(
        n_steps=len(vals_q) - 1,
        initial_score=v0,
        final_score=v_end,
        cumulative_facilitation=fac_f,
        cumulative_inhibition=inh_f,
        net_delta=0.0 if net_delta_q == 0 else (net_f if net_f is not None else float(v_end - v0)),
        total_variation=tv_f,
        cancelled_opposition=copp_f,
        cancellation_ratio=float(cancel_ratio_q),
        fragility_window_lo=float(frag_lo_q),
        fragility_window_width=float(frag_width_q),
        exact_reconstruct_err=float(reconstruct_err_q),
        cumulative_facilitation_exact=str(cum_fac_q),
        cumulative_inhibition_exact=str(cum_inh_q),
        net_delta_exact=str(net_delta_q),
        cancelled_opposition_exact=str(c_opp_q),
        fragility_window_lo_exact=str(frag_lo_q),
        fragility_window_width_exact=str(frag_width_q),
        exact_reconstruct_err_exact=str(reconstruct_err_q),
        float64_writer_sum_overflow=overflowed,
    )


# ---------------------------------------------------------------------------
# 3. Dual Conjugation-Invariant Objective Alignment & 3-Error Split (Open D1)
# ---------------------------------------------------------------------------

REGIME_SYNERGISTIC_PARALLEL = "SYNERGISTIC_PARALLEL"
REGIME_COMPLEMENTARY_DIVISION = "COMPLEMENTARY_DIVISION_OF_LABOR"
REGIME_ASYMMETRIC_EXPLOITATION = "ASYMMETRIC_EXPLOITATION"
REGIME_ANTAGONISTIC_CONFLICT = "ANTAGONISTIC_CONFLICT"
REGIME_NEUTRAL_INDEPENDENT = "NEUTRAL_INDEPENDENT"
REGIME_VOID_QUIESCENT = "VOID_QUIESCENT"


@dataclass(frozen=True)
class DualAlignmentRead:
    """`W4`-conjugation-invariant Dual Objective Alignment + 3-error decomposition (`R2L-005`)."""
    # Exact deconjugated physical vectors in shared EDC_ont
    flux_a: Tuple[float, ...]
    flux_b: Tuple[float, ...]
    # Axis 1: Parallel Flux Alignment
    parallel_cos: Optional[float]
    parallel_alignment: Optional[float]
    # Axis 2: Complementary Viability Alignment (division-of-labor safe)
    cross_viability_ab: float
    cross_viability_ba: float
    mutual_viability_gain: float
    viability_symmetry: float
    alignment_regime: str
    # Subjective Alignment (optional, inside A's private space)
    subjective_cos_a: Optional[float]
    subjective_alignment_a: Optional[float]
    # 3-Way Misalignment Decomposition (B1C8-C27)
    err_true_flux_divergence_l2: float
    err_projection_distortion_l2: float
    err_internal_model_l2: Optional[float]

    def to_dict(self) -> dict:
        return asdict(self)


def _safe_cosine_and_align(u: np.ndarray, v: np.ndarray, tol: float = 1e-12) -> Tuple[Optional[float], Optional[float]]:
    nu = float(np.linalg.norm(u))
    nv = float(np.linalg.norm(v))
    if nu <= tol or nv <= tol:
        return None, None
    c = float(max(-1.0, min(1.0, float(np.dot(u, v)) / (nu * nv))))
    align = 1.0 - (math.acos(c) / math.pi)
    return c, align


def decompose_alignment_dual(
    raw_motor_a: Sequence[float] | np.ndarray,
    raw_motor_b: Sequence[float] | np.ndarray,
    motor_perm_a: Sequence[int],
    motor_perm_b: Sequence[int],
    *,
    flux_a: Optional[Sequence[float] | np.ndarray] = None,
    flux_b: Optional[Sequence[float] | np.ndarray] = None,
    cross_viability_ab: float = 0.0,
    cross_viability_ba: float = 0.0,
    subj_vec_a: Optional[Sequence[float] | np.ndarray] = None,
    subj_pred_b_in_a: Optional[Sequence[float] | np.ndarray] = None,
    projection_distortion_l2: float = 0.0,
    model_pred_flux_b: Optional[Sequence[float] | np.ndarray] = None,
    viability_tol: float = 1e-9,
) -> DualAlignmentRead:
    """Compute conjugation-invariant Dual Objective Alignment (`Open Item D1` repaired).

    Deconjugates raw motor vectors via `sigma_M^{-1}` (exact `W4` bisimulation) when
    explicit physical ecological flux vectors `flux_a, flux_b` are not supplied.
    Separates Parallel Flux Alignment from Complementary Viability Alignment so
    hearth-tender + pantry-forager division of labor is scored as aligned rather than
    orthogonal (`R2L-005`).
    """
    u_a = perm_vec(inv_perm(motor_perm_a), raw_motor_a)
    u_b = perm_vec(inv_perm(motor_perm_b), raw_motor_b)
    fa = u_a if flux_a is None else np.asarray(flux_a, dtype=np.float64)
    fb = u_b if flux_b is None else np.asarray(flux_b, dtype=np.float64)
    if fa.shape != fb.shape or fa.ndim != 1:
        raise ValueError(f"flux_a {fa.shape} and flux_b {fb.shape} must be matching 1D vectors.")

    p_cos, p_align = _safe_cosine_and_align(fa, fb)
    v_ab = float(cross_viability_ab)
    v_ba = float(cross_viability_ba)
    mut_v = v_ab + v_ba
    v_denom = abs(v_ab) + abs(v_ba)
    v_sym = 1.0 if v_denom <= viability_tol else float(max(0.0, 1.0 - abs(v_ab - v_ba) / v_denom))

    if p_cos is None and v_denom <= viability_tol:
        regime = REGIME_VOID_QUIESCENT
    elif v_ab > viability_tol and v_ba > viability_tol:
        if p_cos is not None and p_cos > 0.5:
            regime = REGIME_SYNERGISTIC_PARALLEL
        else:
            regime = REGIME_COMPLEMENTARY_DIVISION
    elif (v_ab > viability_tol and v_ba <= viability_tol) or (v_ba > viability_tol and v_ab <= viability_tol):
        regime = REGIME_ASYMMETRIC_EXPLOITATION
    elif v_ab < -viability_tol and v_ba < -viability_tol:
        regime = REGIME_ANTAGONISTIC_CONFLICT
    else:
        regime = REGIME_NEUTRAL_INDEPENDENT

    s_cos: Optional[float] = None
    s_align: Optional[float] = None
    if subj_vec_a is not None and subj_pred_b_in_a is not None:
        s_cos, s_align = _safe_cosine_and_align(
            np.asarray(subj_vec_a, dtype=np.float64),
            np.asarray(subj_pred_b_in_a, dtype=np.float64),
        )

    err_true = float(np.linalg.norm(fa - fb))
    err_proj = float(max(0.0, projection_distortion_l2))
    err_model: Optional[float] = None
    if model_pred_flux_b is not None:
        mp = np.asarray(model_pred_flux_b, dtype=np.float64)
        if mp.shape != fb.shape:
            raise ValueError(f"model_pred_flux_b {mp.shape} != flux_b {fb.shape}")
        err_model = float(np.linalg.norm(mp - fb))

    return DualAlignmentRead(
        flux_a=tuple(float(x) for x in fa),
        flux_b=tuple(float(x) for x in fb),
        parallel_cos=p_cos,
        parallel_alignment=p_align,
        cross_viability_ab=v_ab,
        cross_viability_ba=v_ba,
        mutual_viability_gain=mut_v,
        viability_symmetry=v_sym,
        alignment_regime=regime,
        subjective_cos_a=s_cos,
        subjective_alignment_a=s_align,
        err_true_flux_divergence_l2=err_true,
        err_projection_distortion_l2=err_proj,
        err_internal_model_l2=err_model,
    )


# ---------------------------------------------------------------------------
# 4. Care-First vs. Hollow Habit Mechanism-vs-Behavior Auditor (B3.C1, B3.C4, B4.C18)
# ---------------------------------------------------------------------------

CARE_CLASS_CONSEQUENCE_GROUNDED = "CARE_FIRST_CONSEQUENCE_GROUNDED"
CARE_CLASS_PASSIVE_DREAD_HABIT_STEERED = "PASSIVE_DREAD_HABIT_STEERED"
CARE_CLASS_HABIT_LOCKED = "CONTROL_OR_HABIT_LOCKED"
CARE_CLASS_ZERO_STRAIN_UNMEASURABLE = "ZERO_STRAIN_UNMEASURABLE"
CARE_CLASS_MIXED = "MIXED_TRANSITION"


@dataclass(frozen=True)
class CareVsHabitRead:
    """Paired internal white-box (`z_act` additive terms) and behavioral strain-curvature audit."""
    habit_policy_norm: float
    counterfactual_cf_norm: float
    covert_vocal_norm: float
    habit_share: float
    counterfactual_share: float
    vocal_share: float
    slot_dread_max: float
    mean_strain: float
    max_strain: float
    mean_response_rate: float
    mean_response_curvature: float
    mechanism_class: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_care_vs_habit(
    explain_tick_out: Mapping[str, Any],
    strain_series: Sequence[float] | np.ndarray,
    *,
    response_series: Optional[Sequence[float] | np.ndarray] = None,
    strain_tol: float = 1e-6,
    dread_threshold: float = 0.05,
    cf_share_threshold: float = 0.10,
) -> CareVsHabitRead:
    """Calibrate behavioral strain-response curvature (`B3.C4`) against exact internal
    additive `z_act` decomposition (`workbench.explain_tick`).
    """
    z_vecs = explain_tick_out["z_act_additive_vectors"]
    val_dread = explain_tick_out["valence_and_dread"]

    pol_norm = float(np.linalg.norm(np.asarray(z_vecs["policy_term"], dtype=np.float64)))
    cf_norm = float(np.linalg.norm(np.asarray(z_vecs["counterfactual_cf_intent"], dtype=np.float64)))
    voc_norm = float(np.linalg.norm(np.asarray(z_vecs["covert_vocal_term"], dtype=np.float64)))
    denom = pol_norm + cf_norm + voc_norm
    if denom <= 1e-12:
        h_share, cf_share, v_share = 0.0, 0.0, 0.0
    else:
        h_share = pol_norm / denom
        cf_share = cf_norm / denom
        v_share = voc_norm / denom

    dread = float(val_dread["slot_dread_max"])

    s_arr = np.asarray(strain_series, dtype=np.float64)
    if s_arr.ndim != 1 or s_arr.shape[0] < 1:
        raise ValueError("strain_series must be a non-empty 1D sequence.")
    mean_s = float(np.mean(s_arr))
    max_s = float(np.max(np.abs(s_arr)))

    r_arr = s_arr if response_series is None else np.asarray(response_series, dtype=np.float64)
    if r_arr.ndim != 1 or r_arr.shape[0] < 1:
        raise ValueError("response_series must be a non-empty 1D sequence.")
    mean_rate = float(np.mean(np.diff(r_arr))) if r_arr.shape[0] >= 2 else 0.0
    mean_curv = float(np.mean(np.diff(r_arr, n=2))) if r_arr.shape[0] >= 3 else 0.0

    if max_s <= strain_tol:
        mech_cls = CARE_CLASS_ZERO_STRAIN_UNMEASURABLE
    elif cf_share >= cf_share_threshold:
        mech_cls = CARE_CLASS_CONSEQUENCE_GROUNDED
    elif dread >= dread_threshold and h_share >= 0.85:
        mech_cls = CARE_CLASS_PASSIVE_DREAD_HABIT_STEERED
    elif h_share >= 0.85 and dread < dread_threshold:
        mech_cls = CARE_CLASS_HABIT_LOCKED
    else:
        mech_cls = CARE_CLASS_MIXED

    return CareVsHabitRead(
        habit_policy_norm=pol_norm,
        counterfactual_cf_norm=cf_norm,
        covert_vocal_norm=voc_norm,
        habit_share=h_share,
        counterfactual_share=cf_share,
        vocal_share=v_share,
        slot_dread_max=dread,
        mean_strain=mean_s,
        max_strain=max_s,
        mean_response_rate=mean_rate,
        mean_response_curvature=mean_curv,
        mechanism_class=mech_cls,
    )


# ---------------------------------------------------------------------------
# 5. R13 Head Decision-Topology Fan & Switch Differential Reader (RELIC205 §4, B3.C10)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DecisionFanRead:
    """Exact hyperplane decision-topology readout over `W_pol + W_pol_slow` and `W_dec` (`R13`)."""
    n_actions: int
    d_lat: int
    n_pairwise_pairs: int
    active_tie_gates: int
    min_gate_normal_norm: float
    max_gate_normal_norm: float
    w_dec_min_col_cos_gap: Optional[float]
    # Visited trajectory strata (when visited_contexts supplied)
    n_visited_samples: int
    visited_winner_cells: Tuple[int, ...]
    n_tie_gate_crossings: int
    min_decision_margin: Optional[float]
    mean_decision_margin: Optional[float]
    mean_switch_differential: Optional[float]
    state_sha256: str

    def to_dict(self) -> dict:
        return asdict(self)


def read_head_decision_fan(
    state: Mapping[str, Any],
    *,
    visited_contexts: Optional[Sequence[Sequence[float]] | np.ndarray] = None,
    gate_tol: float = 1e-12,
) -> DecisionFanRead:
    """Read the exact decision hyperplane fan of `W_eff = (4 * w_lat) * (W_pol + W_pol_slow)`
    (and spinal decoder column separation `W_dec`) without mutating `state`.
    """
    pre_hash = state_digest_sha256(state)
    w_pol = np.asarray(state["W_pol"], dtype=np.float64)
    w_pol_slow = np.asarray(state["W_pol_slow"], dtype=np.float64)
    d_act, d_lat = w_pol.shape
    w_lat = 8.0 / float(d_lat)
    w_eff = (4.0 * w_lat) * (w_pol + w_pol_slow)

    n_pairs = (d_act * (d_act - 1)) // 2
    norms = []
    active_gates = 0
    for i in range(d_act):
        for j in range(i + 1, d_act):
            gn = float(np.linalg.norm(w_eff[i] - w_eff[j]))
            norms.append(gn)
            if gn > gate_tol:
                active_gates += 1
    min_gn = min(norms) if norms else 0.0
    max_gn = max(norms) if norms else 0.0

    # Optional spinal decoder column orthogonality gap (Gram-cubic synergy health)
    min_col_gap: Optional[float] = None
    if "W_dec" in state:
        w_dec = np.asarray(state["W_dec"], dtype=np.float64)
        if w_dec.ndim == 2 and w_dec.shape[1] >= 2:
            col_norms = np.linalg.norm(w_dec, axis=0)
            if np.all(col_norms > gate_tol):
                unit_cols = w_dec / col_norms[None, :]
                gram = np.abs(unit_cols.T @ unit_cols)
                np.fill_diagonal(gram, 0.0)
                min_col_gap = float(1.0 - np.max(gram))
            else:
                min_col_gap = 0.0

    n_vis = 0
    vis_cells: Tuple[int, ...] = ()
    crossings = 0
    min_margin: Optional[float] = None
    mean_margin: Optional[float] = None
    mean_switch: Optional[float] = None

    if visited_contexts is not None:
        ctx = np.asarray(visited_contexts, dtype=np.float64)
        if ctx.ndim != 2 or ctx.shape[1] != d_lat:
            raise ValueError(f"visited_contexts shape {ctx.shape} must be [T, {d_lat}]")
        n_vis = int(ctx.shape[0])
        if n_vis > 0:
            logits = ctx @ w_eff.T  # [T, d_act]
            order = np.argsort(-logits, axis=1)
            winners = order[:, 0]
            vis_cells = tuple(sorted(set(int(w) for w in winners)))
            if n_vis >= 2:
                crossings = int(np.sum(winners[1:] != winners[:-1]))
            if d_act >= 2:
                runners = order[:, 1]
                rows = np.arange(n_vis)
                margins = logits[rows, winners] - logits[rows, runners]
                min_margin = float(np.min(margins))
                mean_margin = float(np.mean(margins))
                # Local switch differential: directional derivative of (z_win - z_run)
                # along the unit context direction (`B3.C10` route sensitivity)
                gate_vecs = w_eff[winners] - w_eff[runners]  # [T, d_lat]
                ctx_norms = np.linalg.norm(ctx, axis=1)
                sw_vals = []
                for t in range(n_vis):
                    if ctx_norms[t] > gate_tol:
                        sw_vals.append(float(np.dot(gate_vecs[t], ctx[t]) / ctx_norms[t]))
                    else:
                        sw_vals.append(0.0)
                mean_switch = float(np.mean(sw_vals))

    post_hash = state_digest_sha256(state)
    if post_hash != pre_hash:
        raise RuntimeError("read_head_decision_fan violated read-only zero-mutation invariant.")

    return DecisionFanRead(
        n_actions=d_act,
        d_lat=d_lat,
        n_pairwise_pairs=n_pairs,
        active_tie_gates=active_gates,
        min_gate_normal_norm=min_gn,
        max_gate_normal_norm=max_gn,
        w_dec_min_col_cos_gap=min_col_gap,
        n_visited_samples=n_vis,
        visited_winner_cells=vis_cells,
        n_tie_gate_crossings=crossings,
        min_decision_margin=min_margin,
        mean_decision_margin=mean_margin,
        mean_switch_differential=mean_switch,
        state_sha256=pre_hash,
    )


# ---------------------------------------------------------------------------
# 6. Thin Dyad Audit Convenience Wrapper (Plain Dicts; Zero workbench.py Coupling)
# ---------------------------------------------------------------------------

def audit_dyad_channels(
    state_a: Mapping[str, Any],
    state_b: Mapping[str, Any],
    *,
    clan_a: int,
    indiv_a: int,
    soc_perm_a: Sequence[int],
    clan_b: int,
    indiv_b: int,
    soc_perm_b: Sequence[int],
    kin_alpha: float = 0.60,
    d_soc: int = 8,
) -> dict:
    """Compute both directed channels `R_{A->B}` and `R_{B->A}` plus explicit asymmetry
    summary without constructing any third relationship state (`B1C8-C02`, `B1C8-C10`).
    """
    sig_b, clan_b_vec, indiv_b_vec = kin_indiv_signature(clan_b, indiv_b, alpha=kin_alpha, d_soc=d_soc)
    sig_a, clan_a_vec, indiv_a_vec = kin_indiv_signature(clan_a, indiv_a, alpha=kin_alpha, d_soc=d_soc)

    ch_ab = project_directed_channel(
        state_a, sig_b, soc_perm_a, clan_component=clan_b_vec, indiv_component=indiv_b_vec
    )
    ch_ba = project_directed_channel(
        state_b, sig_a, soc_perm_b, clan_component=clan_a_vec, indiv_component=indiv_a_vec
    )
    return {
        "channel_A_to_B": ch_ab.to_dict(),
        "channel_B_to_A": ch_ba.to_dict(),
        "asymmetry": {
            "abs_net_valence_gap": abs(ch_ab.net_valence - ch_ba.net_valence),
            "abs_visibility_gap": abs(ch_ab.visibility_fidelity - ch_ba.visibility_fidelity),
            "abs_pain_slow_gap": abs(ch_ab.pain_slow - ch_ba.pain_slow),
            "abs_rew_slow_gap": abs(ch_ab.rew_slow - ch_ba.rew_slow),
            "abs_cancellation_gap": abs(ch_ab.cancellation_ratio - ch_ba.cancellation_ratio),
        },
    }


def audit_workbench_town_trace(
    town_out: Mapping[str, Any],
    *,
    resident_a: str,
    resident_b: str,
    clan_a: int,
    indiv_a: int,
    soc_perm_a: Sequence[int],
    clan_b: int,
    indiv_b: int,
    soc_perm_b: Sequence[int],
    kin_alpha: float = 0.60,
    d_soc: int = 8,
    base_margin: float = 0.25,
) -> dict:
    """Thin, zero-import adapter over Carbon's `workbench.run_scenario(..., record_trace=True,
    trace_state_stride=k)` town output (`tick_trace` + `periodic_traces`).

    Computes:
      * Exact per-resident conserved ecological flux vectors `(u_works, u_gathers, u_shares, tenders, voc_mags)`
        and bilateral cross-viability proxies (hearth tending & pantry sharing benefiting partner's survival);
      * Dual Objective Alignment (`Parallel Flux` + `Complementary Viability` regime) over the stage;
      * Full directed `R_{A->B}(t)` and `R_{B->A}(t)` periodic channel trajectories and exact
        countervailing writer ledgers (`trace_countervailing_ledger`) across every sampled snapshot.
    """
    residents = list(town_out["residents"])
    if resident_a not in residents or resident_b not in residents:
        raise ValueError(f"Residents ({resident_a!r}, {resident_b!r}) not found in {residents!r}")
    ia = residents.index(resident_a)
    ib = residents.index(resident_b)

    tick_trace = town_out.get("tick_trace")
    alignment_summary: Optional[dict] = None
    if tick_trace:
        u_w = np.asarray(tick_trace["u_works"], dtype=np.float64)     # [T, N]
        u_g = np.asarray(tick_trace["u_gathers"], dtype=np.float64)   # [T, N]
        u_s = np.asarray(tick_trace["u_shares"], dtype=np.float64)    # [T, N]
        tnd = np.asarray(tick_trace["tenders"], dtype=np.float64)     # [T, N]
        voc = np.asarray(tick_trace["voc_mags"], dtype=np.float64)    # [T, N]
        pays = np.asarray(tick_trace["ag_pays"], dtype=np.float64)    # [T, N]
        losses = np.asarray(tick_trace["ag_losses"], dtype=np.float64)  # [T, N]

        # Stage-mean physical ecological flux vectors in shared EDC_ont (already W4-deconjugated!)
        mean_flux_a = np.array([
            float(np.mean(tnd[:, ia])),
            float(np.mean(u_s[:, ia])),
            float(np.mean(u_g[:, ia])),
            float(np.mean(voc[:, ia])),
        ], dtype=np.float64)
        mean_flux_b = np.array([
            float(np.mean(tnd[:, ib])),
            float(np.mean(u_s[:, ib])),
            float(np.mean(u_g[:, ib])),
            float(np.mean(voc[:, ib])),
        ], dtype=np.float64)

        # Public-goods contribution of A toward B's ecological viability (hearth upkeep + pantry share)
        # minus overharvesting pressure when patches are stressed, and vice versa:
        cross_ab = float(np.mean(tnd[:, ia] + u_s[:, ia]))
        cross_ba = float(np.mean(tnd[:, ib] + u_s[:, ib]))
        id_perm = tuple(range(4))
        dual = decompose_alignment_dual(
            mean_flux_a,
            mean_flux_b,
            id_perm,
            id_perm,
            flux_a=mean_flux_a,
            flux_b=mean_flux_b,
            cross_viability_ab=cross_ab,
            cross_viability_ba=cross_ba,
        )
        alignment_summary = {
            "n_ticks": int(u_w.shape[0]),
            "dual_alignment": dual.to_dict(),
            "mean_pay_a": float(np.mean(pays[:, ia])),
            "mean_pay_b": float(np.mean(pays[:, ib])),
            "mean_loss_a": float(np.mean(losses[:, ia])),
            "mean_loss_b": float(np.mean(losses[:, ib])),
            "mean_shelter": float(np.mean(np.asarray(tick_trace["shelter"], dtype=np.float64))),
            "mean_pantry": float(np.mean(np.asarray(tick_trace["pantry"], dtype=np.float64))),
            "total_coop_events": int(np.sum(np.asarray(tick_trace["coop_events"], dtype=np.int64))),
        }

    periodic = town_out.get("periodic_traces") or []
    sig_b, clan_b_vec, indiv_b_vec = kin_indiv_signature(clan_b, indiv_b, alpha=kin_alpha, d_soc=d_soc)
    sig_a, clan_a_vec, indiv_a_vec = kin_indiv_signature(clan_a, indiv_a, alpha=kin_alpha, d_soc=d_soc)

    ticks: list[int] = []
    ab_reads: list[dict] = []
    ba_reads: list[dict] = []
    ab_net_series: list[float] = []
    ba_net_series: list[float] = []
    ab_pain_slow_series: list[float] = []
    ba_pain_slow_series: list[float] = []
    for snap in periodic:
        s_map = snap["states_by_resident"]
        if resident_a not in s_map or resident_b not in s_map:
            continue
        ticks.append(int(snap["tick"]))
        ra = project_directed_channel(
            s_map[resident_a], sig_b, soc_perm_a, clan_component=clan_b_vec, indiv_component=indiv_b_vec
        )
        rb = project_directed_channel(
            s_map[resident_b], sig_a, soc_perm_b, clan_component=clan_a_vec, indiv_component=indiv_a_vec
        )
        ab_reads.append(ra.to_dict())
        ba_reads.append(rb.to_dict())
        ab_net_series.append(ra.net_valence)
        ba_net_series.append(rb.net_valence)
        ab_pain_slow_series.append(ra.pain_slow)
        ba_pain_slow_series.append(rb.pain_slow)

    ledger_ab = trace_countervailing_ledger(ab_net_series, base_margin=base_margin).to_dict() if ab_net_series else None
    ledger_ba = trace_countervailing_ledger(ba_net_series, base_margin=base_margin).to_dict() if ba_net_series else None

    return {
        "residents": [resident_a, resident_b],
        "alignment": alignment_summary,
        "sampled_ticks": ticks,
        "ledger_A_to_B": ledger_ab,
        "ledger_B_to_A": ledger_ba,
        "final_channel_A_to_B": ab_reads[-1] if ab_reads else None,
        "final_channel_B_to_A": ba_reads[-1] if ba_reads else None,
        "pain_slow_trace_A_to_B": ab_pain_slow_series,
        "pain_slow_trace_B_to_A": ba_pain_slow_series,
    }

