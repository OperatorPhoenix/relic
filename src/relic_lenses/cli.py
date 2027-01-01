"""Standalone CLI for `relic-lenses` (`python -m relic_lenses {self-check,inspect,boundary}`)."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys
from typing import Any

from . import __version__
from .certificates import (
    certify_sheaf_cutset_with_vk,
    certify_strain_ceiling_with_vk,
    run_all_certificates,
    verify_relic_receipt_integrity,
)
from .resumable_audit import audit_relic_trajectory_resumable

BOUNDARIES: list[dict[str, Any]] = [
  {
    "id": "RELIC-B01",
    "boundary_id": "RELIC-B01",
    "title": "Exact Rational Algebraic Certification vs. Continuous-State Dynamical Approximations",
    "description": "Lean 4 theorems in Relic prove exact algebraic/topological laws over ℝ and ℚ; Python runtime certificates use exact Fraction Gauss-Jordan solvers (zero limit_denominator, zero float lstsq masking) and abstain fail-closed when formal premises such as hobs0 are falsified.",
    "statement": "Lean 4 theorems in Relic prove exact algebraic/topological laws over ℝ and ℚ; Python runtime certificates use exact Fraction Gauss-Jordan solvers (zero limit_denominator, zero float lstsq masking) and abstain fail-closed when formal premises such as hobs0 are falsified."
  },
  {
    "id": "RELIC-B02",
    "boundary_id": "RELIC-B02",
    "title": "Epistemic Firewall in Book 3 (Structural Necessity vs. Phenomenal Equivalence)",
    "description": "Having-vs-Reading and C-threshold results certify structural and dynamical invariants (e.g., quiescent cost-aliasing unmasking and persistence corridors); they do not claim phenomenal consciousness equivalence.",
    "statement": "Having-vs-Reading and C-threshold results certify structural and dynamical invariants (e.g., quiescent cost-aliasing unmasking and persistence corridors); they do not claim phenomenal consciousness equivalence."
  },
  {
    "id": "RELIC-B03",
    "boundary_id": "RELIC-B03",
    "title": "Finite-Horizon Self-Referential Blindspots and Meta-Observer Escape",
    "description": "Lawvere fixed-point and self-RDT impossibility theorems establish strict capacity ceilings for internal self-models; external or strictly higher-capacity meta-observers escape only within verified cardinality and observability hypotheses.",
    "statement": "Lawvere fixed-point and self-RDT impossibility theorems establish strict capacity ceilings for internal self-models; external or strictly higher-capacity meta-observers escape only within verified cardinality and observability hypotheses."
  },
  {
    "id": "RELIC-B04",
    "boundary_id": "RELIC-B04",
    "title": "Embodied Social-Commons Bridge Deferred Out of Standalone Relic",
    "description": "Two social-commons eligibility-lag bridge theorems (RELIC-SNIP-1) are documented in RELIC_CROSS_PILLAR_BRIDGES.md and deferred so standalone relic depends strictly on mathlib, verification-kernel, and economic-networks.",
    "statement": "Two social-commons eligibility-lag bridge theorems (RELIC-SNIP-1) are documented in RELIC_CROSS_PILLAR_BRIDGES.md and deferred so standalone relic depends strictly on mathlib, verification-kernel, and economic-networks."
  }
]


def run_self_check() -> dict[str, Any]:
    """Run deterministic self-verification across all 8 RELIC certificate families, Semantic C14 v2 states, and resumption parity."""
    certs = run_all_certificates()
    checks: dict[str, bool] = {}
    digests: dict[str, str] = {}
    all_ok = True
    for name, bundle in certs.items():
        v = verify_relic_receipt_integrity(bundle)
        ok_i = bool(v["verified"] and bundle["holds"] and bundle["certificate_status"] == "exact")
        checks[name] = ok_i
        digests[name] = bundle["receipt_sha256"]
        if not ok_i:
            all_ok = False

    # Semantic C14 v2 negative/conditional states:
    # (a) 2-loop sheaf with cutset=[0] (leaves cycle outside S -> hobs0 refuted!)
    edges_2l = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (4, 5), (5, 3)]
    d0 = [[0] * 6 for _ in range(7)]
    for idx, (u, v) in enumerate(edges_2l):
        d0[idx][v] = 1
        d0[idx][u] = -1
    c_hobs0_ref = certify_sheaf_cutset_with_vk(d0, [0.0001] * 7, [0])
    v_hobs0 = verify_relic_receipt_integrity(c_hobs0_ref)
    hobs0_ok = bool(
        v_hobs0["verified"]
        and (not c_hobs0_ref["holds"])
        and c_hobs0_ref["theorem_applicability"]["applicability_status"] == "refuted"
        and "hobs0" in c_hobs0_ref["theorem_applicability"]["falsified_hypotheses"]
    )
    checks["sheaf_hobs0_refuted_at_1e4"] = hobs0_ok

    # (b) Conditional & unresolved strain ceiling
    c_cond = certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, assume_conservation=True)
    v_cond = verify_relic_receipt_integrity(c_cond)
    cond_ok = bool(
        v_cond["verified"]
        and (not c_cond["holds"])
        and c_cond["conditional_holds"]
        and c_cond["certificate_status"] == "conditional"
        and c_cond["theorem_applicability"]["applicability_status"] == "conditionally_applicable"
    )
    checks["strain_conditional_c14v2"] = cond_ok

    c_unres = certify_strain_ceiling_with_vk(40, Fraction(2, 5), 18, assume_conservation=False)
    v_unres = verify_relic_receipt_integrity(c_unres)
    unres_ok = bool(
        v_unres["verified"]
        and (not c_unres["holds"])
        and (not c_unres["conditional_holds"])
        and c_unres["certificate_status"] == "bounded_incomplete"
        and c_unres["theorem_applicability"]["applicability_status"] == "unresolved"
    )
    checks["strain_unresolved_c14v2"] = unres_ok

    # (c) Resumption equivalence
    series = [0.0, 1.0, -0.5, 0.5, 0.75, 0.25, 0.5]
    fresh = audit_relic_trajectory_resumable(series, base_margin=0.25)
    ckpt = audit_relic_trajectory_resumable(series, base_margin=0.25, stop_after_steps=2)
    resumed = audit_relic_trajectory_resumable(series, base_margin=0.25, resume=ckpt)
    resump_ok = bool(fresh == resumed and fresh["result_sha256"] == resumed["result_sha256"])
    checks["resumption_equivalence"] = resump_ok

    all_ok = bool(all_ok and hobs0_ok and cond_ok and unres_ok and resump_ok)
    return {
        "package": "relic-lenses",
        "version": __version__,
        "all_pass": all_ok,
        "checks": checks,
        "receipt_digests": digests,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="relic-lenses", description="RELIC Pillar V lenses, 5-Book canon & Semantic C14 v2 certificates CLI.")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("self-check", help="Run deterministic self-verification across all certificate families.")
    sub.add_parser("inspect", help="Print package version, module surface, and upstream dependencies.")
    bp = sub.add_parser("boundary", help="Print known mathematical boundaries RELIC-B01..RELIC-B04.")
    bp.add_argument("boundary_id", nargs="?", default=None)
    args = ap.parse_args(argv)

    cmd = args.cmd or "inspect"
    if cmd == "self-check":
        rep = run_self_check()
        print(json.dumps(rep, indent=2, sort_keys=True))
        return 0 if rep["all_pass"] else 1
    if cmd == "boundary":
        if args.boundary_id:
            matches = [b for b in BOUNDARIES if b["boundary_id"] == args.boundary_id]
            if not matches:
                print(json.dumps({"error": f"Unknown boundary: {args.boundary_id}"}), file=sys.stderr)
                return 2
            print(json.dumps(matches[0], indent=2, ensure_ascii=False))
            return 0
        print(json.dumps(BOUNDARIES, indent=2, ensure_ascii=False))
        return 0

    info = {
        "package": "relic-lenses",
        "version": __version__,
        "python_import": "relic_lenses",
        "upstream_dependencies": [
            "numpy>=1.24",
            "verification-kernel>=0.1.0,<0.2",
            "economic-networks>=0.1.0,<0.2",
        ],
        "modules": [
            "relic_lenses.relic_lens",
            "relic_lenses.federation_lens",
            "relic_lenses.having_reading_lens",
            "relic_lenses.single_agent_physics_lens",
            "relic_lenses.relic_cross_field_cert",
            "relic_lenses.gen_book1_coverage",
            "relic_lenses.resumable_audit",
            "relic_lenses.certificates",
            "relic_lenses.cli",
        ],
        "boundary_ids": [b["boundary_id"] for b in BOUNDARIES],
    }
    print(json.dumps(info, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
