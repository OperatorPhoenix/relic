#!/usr/bin/env python3
"""Portable Synthetic Independent Demonstrations for RELIC 2.0 (`relic` v0.1.2).

IMPORTANT PROVENANCE DISTINCTION:
  Every demonstration in this script is explicitly labeled:
      provenance_class = "SYNTHETIC_INDEPENDENT_DEMONSTRATION"
  These clean-room, self-contained synthetic constructions independently demonstrate
  the mathematical and dynamical phenomena discussed in RELIC Books 1-5 using only
  the public `relic_lenses`, `economic_networks`, `verification_kernel`, and `numpy`
  packages (`0` `torch`, `0` private checkpoints, `-I -P -B -O`-safe, `0` bare `assert`s,
  `0` `.limit_denominator`). They are explicitly distinct from archived internal
  historical cohort logs (`HISTORICAL_INTERNAL_COHORT_ARCHIVED`) cited in the text.

Run:
    python -I -P -B -O examples/reproduce_relic_synthetic_demos.py
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import time
from typing import Any

import numpy as np

import relic_lenses as rl
from relic_lenses.certificates import (
    certify_asymmetric_scar_inversion_with_vk,
    certify_governance_nonscalar_with_vk,
    certify_quiescent_aliasing_with_vk,
    certify_sheaf_cutset_with_vk,
    certify_signed_memory_fragility_with_vk,
    verify_relic_receipt_integrity,
)
from relic_lenses.having_reading_lens import (
    ExternalScratchpadReader,
    FrozenAttentionStriationRouter,
    PERSIST_EXTERNAL_STATE,
    PERSIST_FUNCTIONAL_STRIATION,
    audit_context_clear_persistence,
    classify_having_vs_reading_mode,
)
from relic_lenses.relic_cross_field_cert import certify_fx_log_ftap
from verification_kernel.certificates.core import Verdict, verify_verdict


G_EXACT = Fraction(11, 32)
GL_EXACT = Fraction(1, 2)
TAU_EXACT = Fraction(1, 1 << 20)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"RELIC_SYNTHETIC_DEMO_FAIL: {msg}")


def _shrink_tau_q(y: Fraction, tau: Fraction = TAU_EXACT) -> Fraction:
    if y > tau:
        return y - tau
    if y < -tau:
        return y + tau
    return Fraction(0, 1)


def _latch_step_q(z: Fraction, m_s: int, d_ext: Fraction, tau: Fraction = TAU_EXACT) -> Fraction:
    num = G_EXACT * m_s * z * z
    den = GL_EXACT + G_EXACT * (m_s * z * z + d_ext)
    return _shrink_tau_q(num / den, tau=tau)


def _verify_bundle(bundle: dict[str, Any]) -> None:
    res = verify_relic_receipt_integrity(bundle)
    ok = res.get("verified", res.get("ok", False)) if isinstance(res, dict) else bool(res)
    _require(bool(ok), f"Receipt integrity failed for {bundle.get('certificate_id')}")
    vk_raw = bundle.get("vk_verdict")
    if isinstance(vk_raw, dict):
        verify_verdict(Verdict.from_dict(vk_raw))


def _latch_step_f(z: float, m_s: int, d_ext: float, tau: float = float(TAU_EXACT)) -> float:
    g = float(G_EXACT)
    gl = float(GL_EXACT)
    num = g * m_s * z * z
    den = gl + g * (m_s * z * z + d_ext)
    y = num / den
    if y > tau:
        return y - tau
    if y < -tau:
        return y + tau
    return 0.0


def demo_syn_b1() -> dict[str, Any]:
    """SYN-B1: Book 1 signed-memory 21x fragility + tau=0 (6/11) vs tau>0 rim + r=1 vs 0<r<1 tail."""
    frag = certify_signed_memory_fragility_with_vk(Fraction(1, 2), Fraction(5, 1), Fraction(1, 2))
    _verify_bundle(frag)

    # Exact 1-step rational verification at smooth tau=0 rim D_crit^0 = 8/4 - (1/2)/(11/32) = 6/11:
    # z=1/2 is an exact fixed point at tau=0, whereas tau=2^-20 > 0 shifts strictly downward!
    d_rim = Fraction(6, 11)
    z0 = Fraction(1, 2)
    z_smooth_1 = _latch_step_q(z0, 8, d_rim, tau=Fraction(0, 1))
    z_tau_1 = _latch_step_q(z0, 8, d_rim, tau=TAU_EXACT)
    _require(z_smooth_1 == z0, "Expected exact tau=0 fixed point at z=1/2, D^0=6/11")
    _require(z_tau_1 < z0, "Expected tau>0 saddle-node rim shift strictly below 6/11")

    # Above c* (d_ext=1): 1-step exact rational contraction + multi-step r=1 exact-0 vs r=1/2 positive (1-r)^d tail
    _require(_latch_step_q(Fraction(3, 4), 8, Fraction(1, 1), tau=TAU_EXACT) < Fraction(3, 4), "Expected strict subcritical contraction")
    z_r1 = 0.75
    z_rhalf = 0.75
    hit_zero_step = None
    for t in range(1, 40):
        z_r1 = _latch_step_f(z_r1, 8, 1.0)
        if z_r1 == 0.0 and hit_zero_step is None:
            hit_zero_step = t
        f_half = _latch_step_f(z_rhalf, 8, 1.0)
        z_rhalf = 0.5 * z_rhalf + 0.5 * f_half
    _require(hit_zero_step is not None and z_r1 == 0.0, "Expected r=1 finite-time exact-0 collapse")
    _require(z_rhalf > 0.0, "Expected fractional rate r=1/2 strictly positive tail at all finite steps")

    return {
        "demo_id": "SYN-B1",
        "provenance_class": "SYNTHETIC_INDEPENDENT_DEMONSTRATION",
        "passed": True,
        "signed_memory_fragility_holds": bool(frag["holds"]),
        "tau0_rim_6_11_exact_fixed_point": str(z_smooth_1),
        "tau_pos_at_6_11_strictly_below_half": str(z_tau_1),
        "r1_exact_zero_collapse_step": hit_zero_step,
        "r_half_positive_after_39_steps": z_rhalf > 0.0,
    }


def demo_syn_hvr() -> dict[str, Any]:
    """SYN-HVR: Book 3 3-axis Having vs. Reading non-collapsibility & context-clear separation."""
    c000 = classify_having_vs_reading_mode(location_substrate=False, update_automatic=False, access_native=False)
    c011 = classify_having_vs_reading_mode(location_substrate=False, update_automatic=True, access_native=True)
    c100 = classify_having_vs_reading_mode(location_substrate=True, update_automatic=False, access_native=False)
    c111 = classify_having_vs_reading_mode(location_substrate=True, update_automatic=True, access_native=True)
    modes = {c000.mode_label, c011.mode_label, c100.mode_label, c111.mode_label}
    _require(len(modes) == 4, f"Expected 4 distinct landmark modes, got {modes}")

    w0 = np.eye(2, dtype=np.float64)
    q_x = np.array([1.0, 0.0], dtype=np.float64)
    shift_v = np.array([0.0, 0.75], dtype=np.float64)

    # Loaded mimicry vs. context-clear collapse for Functional Striation (0,1,1)
    router = FrozenAttentionStriationRouter(w0)
    base_out = router.forward(q_x)
    router.load_context(q_x, shift_v)
    loaded_out = router.forward(q_x)
    router.clear_context()
    cleared_out = router.forward(q_x)
    striation_read = audit_context_clear_persistence(
        base_out, loaded_out, cleared_out, weight_delta_l2=router.weight_delta_l2()
    )
    _require(striation_read.verdict == PERSIST_FUNCTIONAL_STRIATION, f"Expected striation verdict, got {striation_read.verdict}")
    _require(striation_read.post_clear_shift_l2 < 1e-12, "Striation shift must collapse to 0 on context clear")

    # External scratchpad (1,0,0) depends strictly on explicit reload
    pad = ExternalScratchpadReader(w0)
    pad_base = pad.forward(q_x)
    pad.explicit_write_scratchpad(q_x, shift_v)
    pad_loaded = pad.forward(q_x)
    pad.clear_context(explicit_reload=True)
    pad_reloaded = pad.forward(q_x)
    pad.clear_context(explicit_reload=False)
    pad_native = pad.forward(q_x)
    pad_read = audit_context_clear_persistence(
        pad_base, pad_loaded, pad_reloaded, weight_delta_l2=pad.weight_delta_l2()
    )
    _require(pad_read.verdict == PERSIST_EXTERNAL_STATE, f"Expected external-state verdict, got {pad_read.verdict}")
    _require(float(np.linalg.norm(pad_native - pad_base)) < 1e-12, "Scratchpad native access must collapse to 0 without reload")

    return {
        "demo_id": "SYN-HVR",
        "provenance_class": "SYNTHETIC_INDEPENDENT_DEMONSTRATION",
        "passed": True,
        "four_distinct_landmark_modes": sorted(modes),
        "striation_verdict": striation_read.verdict,
        "striation_loaded_vs_cleared_l2": [striation_read.loaded_shift_l2, striation_read.post_clear_shift_l2],
        "scratchpad_reloaded_verdict": pad_read.verdict,
        "scratchpad_native_shift_l2": float(np.linalg.norm(pad_native - pad_base)),
    }


def demo_syn_fed() -> dict[str, Any]:
    """SYN-FED: Book 2/5 3x cutset suppression (with hobs0 precondition), 5-signal governance & exact FX FTAP."""
    # Exact 3-cycle unit harmonic residual [1, 1, 1] with edge 2 suppressed (hobs0 satisfied!)
    d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    omega = np.array([1.0, 1.0, 1.0])
    cut_ok = certify_sheaf_cutset_with_vk(d0, omega, [2])
    _verify_bundle(cut_ok)
    _require(bool(cut_ok["holds"]), "Expected 3x cutset suppression certificate to hold under hobs0")

    # 5-signal governance non-scalarizability certificate (composed atop economic-networks)
    scores = {
        "endorse": Fraction(1),
        "abstention": Fraction(0),
        "dissent": Fraction(-1),
        "unheardSilence": Fraction(-1, 2),
        "vacancy": Fraction(-2),
    }
    gov = certify_governance_nonscalar_with_vk([1, 2, 3, 4], scores, quorum=2)
    _verify_bundle(gov)
    _require(bool(gov["holds"]), "Expected 5-signal governance non-scalarizability to hold")

    # Fail-closed hobs0 check: suppressing NO edges on a frustrated 3-cycle violates hobs0 -> bounded_incomplete
    cut_bad = certify_sheaf_cutset_with_vk(d0, omega, [])
    _verify_bundle(cut_bad)
    _require(
        cut_bad["certificate_status"] == "bounded_incomplete" and not bool(cut_bad["summary"]["hobs0_satisfied"]),
        "Expected hobs0 violation to withhold bound as bounded_incomplete",
    )

    # Exact multiplicative FX FTAP catches 1 + 2^-54 arbitrage with zero math.log cancellation
    fx_arb = certify_fx_log_ftap(2, [(0, 1), (1, 0)], [Fraction((1 << 54) + 1, 1 << 54), Fraction(1, 1)])
    fx_ok = certify_fx_log_ftap(2, [(0, 1), (1, 0)], [Fraction(3, 2), Fraction(2, 3)])
    _require(fx_arb["exact_arbitrage_free"] is False, "Expected 1+2^-54 arbitrage to be caught")
    _require(fx_ok["exact_arbitrage_free"] is True, "Expected balanced cycle to be arbitrage-free")

    return {
        "demo_id": "SYN-FED",
        "provenance_class": "SYNTHETIC_INDEPENDENT_DEMONSTRATION",
        "passed": True,
        "cutset_3x_holds_under_hobs0": bool(cut_ok["holds"]),
        "cutset_hobs0_violation_withheld_bounded_incomplete": cut_bad["certificate_status"] == "bounded_incomplete",
        "governance_nonscalar_holds": bool(gov["holds"]),
        "fx_2_minus_54_arbitrage_caught": not fx_arb["exact_arbitrage_free"],
        "fx_exact_balanced_cycle_free": bool(fx_ok["exact_arbitrage_free"]),
    }


def demo_syn_rp1_to_rp5() -> dict[str, Any]:
    """SYN-RP1..RP5: Clean-room synthetic demonstrations of the five Reverse-Probe phenomena."""
    # SYN-RP1: Off-equilibrium indicator-zeroing hollowness separation
    def _eval_proposal(indicator_on: Fraction, grounded: bool) -> Fraction:
        internal_drive = Fraction(4, 5) if grounded else Fraction(0, 1)
        bezel_drive = Fraction(1, 1000) if grounded else Fraction(4, 5)
        s = internal_drive + bezel_drive * indicator_on
        return (G_EXACT * 8 * s) / (GL_EXACT + G_EXACT * 8 * s)

    hollow_shift = abs(_eval_proposal(Fraction(1), False) - _eval_proposal(Fraction(0), False))
    grounded_shift = abs(_eval_proposal(Fraction(1), True) - _eval_proposal(Fraction(0), True))
    _require(hollow_shift > 100 * grounded_shift, "Expected hollowness shift >> grounded shift")

    # SYN-RP2: 2nd-order redundant-wing masking (Delta_2 < 0) & 8-point 3rd-order Mobius conjunction isolation
    def _sat_wing(a: int, b: int) -> Fraction:
        s = Fraction(a + b)
        return (G_EXACT * 8 * s) / (GL_EXACT + G_EXACT * 8 * s)

    delta2_redundant = _sat_wing(1, 1) - _sat_wing(1, 0) - _sat_wing(0, 1) + _sat_wing(0, 0)
    _require(delta2_redundant < 0, "Expected negative Delta_2 on redundant saturated wings")

    def _s_order3(x1: int, x2: int, x3: int) -> Fraction:
        # Linear + quadratic distractors + planted Order-3 conjunction (m=5)
        return Fraction(2 * x1 + 3 * x2 + 4 * x1 * x2 + 5 * x1 * x2 * x3)

    delta3 = Fraction(0, 1)
    for b1 in (0, 1):
        for b2 in (0, 1):
            for b3 in (0, 1):
                sign = 1 if (b1 + b2 + b3) % 2 == 1 else -1
                delta3 += sign * _s_order3(b1, b2, b3)
    _require(delta3 == Fraction(5, 1), f"Expected exact Delta_3 == 5, got {delta3}")

    # SYN-RP3: K=4 peer-shunt rejection clique straddling D_crit^0 = 6/11 (sh = 3, m_s = 8)
    # Exact 1-step rational forward-invariance proof on [1/2, 1) for 3/4 active vs strict collapse for 4/4 active
    d_peer = Fraction(3, 16)
    _require(2 * d_peer < Fraction(6, 11) < 3 * d_peer, "Expected K=4 straddle around 6/11")
    _require(_latch_step_q(Fraction(1, 2), 8, 2 * d_peer, tau=TAU_EXACT) > Fraction(1, 2), "Expected [1/2,1) invariant at 3/4 active")
    _require(_latch_step_q(Fraction(1, 2), 8, 3 * d_peer, tau=TAU_EXACT) < Fraction(1, 2), "Expected collapse below 1/2 at 4/4 active")
    z_hold = 0.75
    z_reset = 0.75
    for _ in range(80):
        z_hold = _latch_step_f(z_hold, 8, float(2 * d_peer))
        z_reset = _latch_step_f(z_reset, 8, float(3 * d_peer))
    _require(z_hold > 0.5 and z_reset == 0.0, "Expected 3/4 hold and 4/4 reset to 0")

    # SYN-RP4: 2M countervailing burn & asymmetric scar inversion vs. pure-denominator shunt immunity
    alias_cert = certify_quiescent_aliasing_with_vk(
        Fraction(1, 5), Fraction(1, 5), Fraction(13, 5), Fraction(13, 5),
        Fraction(1, 1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 4), steps=10,
    )
    _verify_bundle(alias_cert)
    scar_cert = certify_asymmetric_scar_inversion_with_vk(
        dt=Fraction(1, 10), lam_rew=Fraction(2, 1), lam_pain=Fraction(1, 2), w0=Fraction(1, 1), n_steps=5,
    )
    _verify_bundle(scar_cert)
    _require(bool(alias_cert["holds"]) and bool(scar_cert["holds"]), "Expected RP4 certificates to hold")

    # SYN-RP5: Unequal m=6 vs m=8 single-shunt D_sleep=1/4 selective pruning + R35 passive rank contrast
    # Exact 1-step rational check: D_sleep=1/4 lies in (1/22, 6/11) -> m=6 contracts strictly while m=8 holds [1/2,1)
    _require(Fraction(1, 22) < Fraction(1, 4) < Fraction(6, 11), "Expected D_sleep=1/4 inside (1/22, 6/11)")
    _require(_latch_step_q(Fraction(1, 2), 6, Fraction(1, 4), tau=TAU_EXACT) < Fraction(1, 2), "Expected m=6 subcritical at D=1/4")
    _require(_latch_step_q(Fraction(1, 2), 8, Fraction(1, 4), tau=TAU_EXACT) > Fraction(1, 2), "Expected m=8 invariant at D=1/4")
    z_m6, z_m8 = 0.75, 0.75
    for _ in range(60):
        z_m6 = _latch_step_f(z_m6, 6, 0.25)
        z_m8 = _latch_step_f(z_m8, 8, 0.25)
    _require(z_m6 == 0.0 and z_m8 > 0.5, "Expected D_sleep=1/4 to prune m=6 and preserve m=8")

    # R35 passive design matrix rank on exploring vs synchronized orbit
    explore_orbit = np.array([[0.2, 0.7, 0.1], [0.8, 0.3, 0.5], [0.4, 0.1, 0.9], [0.6, 0.8, 0.2]])
    sync_orbit = np.array([[0.5, 0.5, 0.5], [0.3, 0.3, 0.3], [0.7, 0.7, 0.7], [0.4, 0.4, 0.4]])
    r_exp = int(np.linalg.matrix_rank(explore_orbit))
    r_sync = int(np.linalg.matrix_rank(sync_orbit))
    _require(r_exp == 3 and r_sync == 1, f"Expected rank 3 vs 1, got {r_exp} vs {r_sync}")

    return {
        "demo_id": "SYN-RP1..RP5",
        "provenance_class": "SYNTHETIC_INDEPENDENT_DEMONSTRATION",
        "passed": True,
        "rp1_hollow_to_grounded_shift_ratio": float(hollow_shift / grounded_shift),
        "rp2_delta2_redundant_wing": str(delta2_redundant),
        "rp2_delta3_order3_exact_recovery": str(delta3),
        "rp3_k4_3active_holds_4active_resets": [float(z_hold), float(z_reset)],
        "rp4_aliasing_and_scar_certs_hold": bool(alias_cert["holds"] and scar_cert["holds"]),
        "rp5_single_shunt_m6_pruned_m8_preserved": [float(z_m6), float(z_m8)],
        "rp5_r35_passive_rank_exploring_vs_sync": [r_exp, r_sync],
    }


def run_all_synthetic_demos() -> dict[str, Any]:
    t0 = time.monotonic()
    results = [
        demo_syn_b1(),
        demo_syn_hvr(),
        demo_syn_fed(),
        demo_syn_rp1_to_rp5(),
    ]
    all_pass = all(bool(r["passed"]) for r in results)
    return {
        "schema_version": "relic-synthetic-independent-demos/v1",
        "provenance_class": "SYNTHETIC_INDEPENDENT_DEMONSTRATION",
        "distinct_from_archived_cohorts": True,
        "relic_lenses_version": rl.__version__,
        "all_pass": all_pass,
        "demo_count": len(results),
        "demos": results,
        "elapsed_sec": round(time.monotonic() - t0, 3),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run RELIC 2.0 portable synthetic independent demonstrations.")
    ap.add_argument("--json-out", type=str, default=None)
    args = ap.parse_args(argv)
    rep = run_all_synthetic_demos()
    out_txt = json.dumps(rep, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if args.json_out:
        with open(args.json_out, "wb") as fh:
            fh.write(out_txt.encode("utf-8"))
    print(out_txt, end="")
    return 0 if rep["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
