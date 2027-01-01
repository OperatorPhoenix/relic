"""Exact-rational RELIC certificates & Semantic `C14` v2 fail-closed integrity validator.

Pure Python stdlib + `verification_kernel.certificates.core` + `economic_networks`, `-I -P -B -O`-safe
(`0` bare `assert`s, `0` `.limit_denominator` calls, `0` float `lstsq`/tolerance masking).

Enforces all four Standing Cross-Library Requirements + **Semantic `C14_THEOREM_APPLICABILITY` v2**:
  1. Every hypothesis entry in `theorem_applicability["hypotheses"]` carries:
     `lean_binder`, `statement`, `executable_check`, `satisfied`, `provenance_class`
     in `{"verified", "inherited", "assumed", "unresolved"}`, and `evidence_ref`
     (REQUIRED non-empty string when `provenance_class in {"inherited", "assumed"}`;
     `satisfied` MUST be `False` when `provenance_class == "unresolved"`).
  2. `theorem_applicability` exposes `provenance_counts`, `assumed_hypotheses`,
     `unresolved_hypotheses`, `falsified_hypotheses`, `unsatisfied_hypotheses`,
     `all_hypotheses_verified_or_inherited`, `all_hypotheses_satisfied` (MUST equal
     `all_hypotheses_verified_or_inherited`), and `applicability_status` in
     `{"unconditionally_applicable", "conditionally_applicable", "unresolved", "refuted"}`.
  3. Strict Verdict Coupling:
     - `holds == True` (and `certificate_status == "exact"`) is FORBIDDEN unless
       `applicability_status == "unconditionally_applicable"`.
     - When `applicability_status == "conditionally_applicable"`, `certificate_status == "conditional"`,
       `holds == False`, `conditional_holds == True`, and `incompleteness_reasons` lists every assumed hypothesis.
     - When `applicability_status in {"unresolved", "refuted"}`, `certificate_status == "bounded_incomplete"`
       and `holds == False`.
     - `conditional_holds`, `incompleteness_reasons`, `summary`, and full `theorem_applicability` are
       hashed into both `decision_projection_sha256` and `receipt_sha256`.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
import re
from typing import Any, Mapping, Sequence

from verification_kernel.certificates.core import (
    Refusal,
    Verdict,
    decide,
    q,
    verify_verdict,
)
from economic_networks.certificates import (
    certify_governance_obstruction_with_vk as _econ_certify_governance,
    verify_econ_receipt_integrity as _econ_verify_receipt,
)

from .relic_cross_field_cert import check_weighted_scalar_obstruction

RELIC_RECEIPT_SCHEMA = "relic-lenses-receipt/v2"
_THEOREM_FQN_RE = re.compile(r"^(Relic|EconomicNetworks|VerificationKernel)(?:\.[A-Za-z0-9_]+){2,}$")
_PROVENANCE_CLASSES = frozenset({"verified", "inherited", "assumed", "unresolved"})
_APPLICABILITY_STATUSES = frozenset(
    {"unconditionally_applicable", "conditionally_applicable", "unresolved", "refuted"}
)

THM_SHEAF_CUTSET_AMP = (
    "EconomicNetworks.SelfReference.FederationSheafEpistemics.multi_cycle_suppression_amplification"
)
THM_GOVERNANCE_NONSCALAR = (
    "EconomicNetworks.SelfReference.FederationSheafEpistemics.governance_no_convex_fiber_weighted_scalarization"
)
THM_QUIESCENT_ALIASING = (
    "Relic.TwoTimescaleEDCHysteresis.additive_cost_aliasing_breaks_under_quiescence"
)
THM_THREE_BOUNDARY_ORDER = (
    "Relic.CatchSurfaceBoundaryOrder.strict_three_boundary_ordering"
)
THM_STRAIN_CEILING = (
    "Relic.CatchSurfaceBoundaryOrder.strain_landing_ceiling_separation"
)
THM_SIGNED_MEMORY_FRAGILITY = (
    "Relic.CausalProvenanceTrustQuotient.balanced_opposition_fragility_window"
)
THM_ASYMMETRIC_SCAR = (
    "Relic.RelationalCalculusModern.asymmetric_decay_iterated_scar_dominance"
)
THM_DUAL_ALIGN_INNER = (
    "Relic.RelationalCalculusModern.dualAlignment_inner_conjugation_invariant"
)
THM_DUAL_ALIGN_SQDIST = (
    "Relic.RelationalCalculusModern.dualAlignment_sqDist_conjugation_invariant"
)


class RelicRefusal(ValueError):
    """Typed fail-closed refusal for `relic-lenses` (`-I -P -B -O`-safe)."""


def relic_check(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise RelicRefusal(f"RELIC[{code}]: {detail}")


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(ch in "0123456789abcdef" for ch in val)


def _canonical_sha256(obj: Mapping[str, Any]) -> str:
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def _q_opt(val: Any) -> Fraction | None:
    if val is None:
        return None
    return q(val)


def _frac_str_opt(val: Fraction | None) -> str | None:
    if val is None:
        return None
    return f"{val.numerator}/{val.denominator}"


def _to_exact_frac(val: Any, name: str) -> Fraction:
    if isinstance(val, bool):
        raise RelicRefusal(f"RELIC[EXACT-TYPE]: Boolean not allowed for {name}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        try:
            return Fraction(val)
        except (ValueError, ZeroDivisionError) as exc:
            raise RelicRefusal(f"RELIC[EXACT-PARSE]: Invalid rational string for {name}: {val!r}") from exc
    if isinstance(val, float):
        if not math.isfinite(val):
            raise RelicRefusal(f"RELIC[EXACT-NONFINITE]: Non-finite float for {name}: {val!r}")
        # Exact IEEE-754 dyadic rational (ZERO limit_denominator, matches lens _to_exact_frac!)
        return Fraction(val)
    # Support numpy scalars cleanly without importing numpy
    if hasattr(val, "item") and callable(val.item):
        return _to_exact_frac(val.item(), name)
    raise RelicRefusal(f"RELIC[EXACT-TYPE]: Unsupported numeric type for {name}: {type(val).__name__}")


# ---------------------------------------------------------------------------
# Exact Rational Gauss-Jordan Cellular-Sheaf Hodge & hobs0 Solver (0 lstsq)
# ---------------------------------------------------------------------------


def _solve_normal_equations_exact(
    mat_a: Sequence[Sequence[Fraction]],
    rhs_b: Sequence[Fraction],
) -> list[Fraction]:
    """Solve exact normal equations `(A^T A) x = A^T b` over `Q` via exact `Fraction` Gauss-Jordan RREF.

    Because `im(A^T A) == im(A^T)` over `Q`, `(A^T A) x = A^T b` is always consistent and `A x`
    is the unique exact `L^2` orthogonal projection of `b` onto `im(A)` (`0` rounding error).
    Free coordinates in `ker(A)` are pinned deterministically to `Fraction(0, 1)`.
    """
    m = len(mat_a)
    if m == 0:
        return []
    n = len(mat_a[0])
    if len(rhs_b) != m:
        raise RelicRefusal(f"RELIC[HODGE-DIM]: rhs len {len(rhs_b)} != rows {m}")
    for row in mat_a:
        if len(row) != n:
            raise RelicRefusal("RELIC[HODGE-RECT]: ragged coboundary matrix")

    # Form augmented matrix [A^T A | A^T b] in exact Fraction arithmetic
    aug: list[list[Fraction]] = []
    for i in range(n):
        r_i: list[Fraction] = []
        for j in range(n):
            acc = Fraction(0, 1)
            for k in range(m):
                a_ki = mat_a[k][i]
                if a_ki != 0:
                    acc += a_ki * mat_a[k][j]
            r_i.append(acc)
        b_i = Fraction(0, 1)
        for k in range(m):
            a_ki = mat_a[k][i]
            if a_ki != 0:
                b_i += a_ki * rhs_b[k]
        r_i.append(b_i)
        aug.append(r_i)

    # Exact Gauss-Jordan elimination to RREF
    pivot_cols: list[int] = []
    pivot_row = 0
    for col in range(n):
        if pivot_row >= n:
            break
        sel = None
        for r in range(pivot_row, n):
            if aug[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        if sel != pivot_row:
            aug[pivot_row], aug[sel] = aug[sel], aug[pivot_row]
        piv = aug[pivot_row][col]
        for j in range(col, n + 1):
            aug[pivot_row][j] /= piv
        for r in range(n):
            if r != pivot_row and aug[r][col] != 0:
                factor = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= factor * aug[pivot_row][j]
        pivot_cols.append(col)
        pivot_row += 1

    sol = [Fraction(0, 1)] * n
    for r, col in enumerate(pivot_cols):
        sol[col] = aug[r][n]
    return sol


def certify_sheaf_hodge_exact(
    delta0: Sequence[Sequence[Any]],
    omega: Sequence[Any],
) -> dict[str, Any]:
    """Exact `Fraction` L^2 cellular-sheaf Hodge decomposition `omega = delta0 @ phi* + h` (`0` rounding)."""
    m = len(delta0)
    relic_check(m >= 1, "SHEAF-EMPTY", "delta0 must have at least 1 row")
    n = len(delta0[0])
    relic_check(n >= 1, "SHEAF-COLS", "delta0 must have at least 1 column")
    relic_check(len(omega) == m, "SHEAF-OMEGA-LEN", f"omega length {len(omega)} != delta0 rows {m}")

    d0_f = [[_to_exact_frac(v, f"delta0[{i}][{j}]") for j, v in enumerate(row)] for i, row in enumerate(delta0)]
    om_f = [_to_exact_frac(v, f"omega[{i}]") for i, v in enumerate(omega)]

    phi_star = _solve_normal_equations_exact(d0_f, om_f)
    exact = [sum((d0_f[i][j] * phi_star[j] for j in range(n)), Fraction(0, 1)) for i in range(m)]
    harm = [om_f[i] - exact[i] for i in range(m)]

    omega_e = sum((x * x for x in om_f), Fraction(0, 1))
    exact_e = sum((x * x for x in exact), Fraction(0, 1))
    harm_e = sum((x * x for x in harm), Fraction(0, 1))
    pyth_err = abs(omega_e - exact_e - harm_e)

    adj_vec = [sum((d0_f[i][j] * harm[i] for i in range(m)), Fraction(0, 1)) for j in range(n)]
    adj_res_sq = sum((x * x for x in adj_vec), Fraction(0, 1))

    return {
        "phi_star": phi_star,
        "exact": exact,
        "harmonic": harm,
        "omega_energy": omega_e,
        "exact_energy": exact_e,
        "harmonic_energy": harm_e,
        "pythagorean_err": pyth_err,
        "adjoint_residual_sq": adj_res_sq,
        "is_decomp_exact": all(om_f[i] == exact[i] + harm[i] for i in range(m)),
        "is_harmonic_exact": adj_res_sq == Fraction(0, 1),
    }


def certify_sheaf_cutset_suppression_exact(
    delta0: Sequence[Sequence[Any]],
    omega: Sequence[Any],
    suppressed_rows: Sequence[int],
    *,
    phi_override: Sequence[Any] | None = None,
) -> dict[str, Any]:
    """Exact `Fraction` cellular-sheaf cutset suppression enforcing `hobs0 : outside_cutset_residual_sq == 0`."""
    m = len(delta0)
    relic_check(m >= 1, "SHEAF-EMPTY", "delta0 must have at least 1 row")
    n = len(delta0[0])
    d0_f = [[_to_exact_frac(v, f"delta0[{i}][{j}]") for j, v in enumerate(row)] for i, row in enumerate(delta0)]
    om_f = [_to_exact_frac(v, f"omega[{i}]") for i, v in enumerate(omega)]

    hodge = certify_sheaf_hodge_exact(d0_f, om_f)
    harm: list[Fraction] = hodge["harmonic"]
    harm_e: Fraction = hodge["harmonic_energy"]

    s_idx = sorted(set(int(r) for r in suppressed_rows))
    relic_check(all(0 <= r < m for r in s_idx), "SHEAF-CUTSET-OOB", f"Suppressed rows out of bounds: {s_idx}")
    s_set = set(s_idx)
    obs_idx = [i for i in range(m) if i not in s_set]

    if phi_override is not None:
        relic_check(len(phi_override) == n, "SHEAF-PHI-LEN", f"phi_override len {len(phi_override)} != {n}")
        phi_supp = [_to_exact_frac(v, f"phi_override[{j}]") for j, v in enumerate(phi_override)]
    elif obs_idx:
        d0_obs = [d0_f[i] for i in obs_idx]
        om_obs = [om_f[i] for i in obs_idx]
        phi_supp = _solve_normal_equations_exact(d0_obs, om_obs)
    else:
        phi_supp = [Fraction(0, 1)] * n

    res_all = [om_f[i] - sum((d0_f[i][j] * phi_supp[j] for j in range(n)), Fraction(0, 1)) for i in range(m)]
    outside_res_sq = sum((res_all[i] * res_all[i] for i in obs_idx), Fraction(0, 1))
    hobs0_ok = all(res_all[i] == Fraction(0, 1) for i in obs_idx) and outside_res_sq == Fraction(0, 1)
    full_hidden_sq = sum((x * x for x in res_all), Fraction(0, 1))
    cutset_h_sq = sum((harm[i] * harm[i] for i in s_idx), Fraction(0, 1))

    amp_lb: Fraction | None
    if not hobs0_ok or (cutset_h_sq == Fraction(0, 1) and harm_e > Fraction(0, 1)):
        amp_lb = None
    elif cutset_h_sq == Fraction(0, 1):
        amp_lb = Fraction(0, 1)
    else:
        amp_lb = (harm_e * harm_e) / cutset_h_sq

    return {
        "hodge": hodge,
        "phi_supp": phi_supp,
        "harmonic_energy": harm_e,
        "cutset_harmonic_energy": cutset_h_sq,
        "outside_cutset_residual_sq": outside_res_sq,
        "hobs0_satisfied": hobs0_ok,
        "full_hidden_residual_sq": full_hidden_sq,
        "cs_lhs": harm_e * harm_e,
        "cs_rhs": cutset_h_sq * full_hidden_sq,
        "amplification_lower_bound": amp_lb,
    }


# ---------------------------------------------------------------------------
# Semantic C14_THEOREM_APPLICABILITY v2 Builder & Fail-Closed Validator
# ---------------------------------------------------------------------------


def _make_theorem_applicability_v2(
    theorem_fqn: str,
    hypotheses: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    relic_check(
        isinstance(theorem_fqn, str) and bool(_THEOREM_FQN_RE.match(theorem_fqn)),
        "TA-FQN",
        f"Invalid theorem_fqn: {theorem_fqn!r}",
    )
    relic_check(len(hypotheses) >= 1, "TA-HYPS-EMPTY", "theorem_applicability.hypotheses must be non-empty")

    norm_hyps: list[dict[str, Any]] = []
    counts = {"verified": 0, "inherited": 0, "assumed": 0, "unresolved": 0}
    assumed_h: list[str] = []
    unresolved_h: list[str] = []
    falsified_h: list[str] = []
    unsatisfied_h: list[str] = []

    for idx, h in enumerate(hypotheses):
        relic_check(isinstance(h, Mapping), "TA-HYP-TYPE", f"hypotheses[{idx}] must be Mapping")
        binder = h.get("lean_binder")
        stmt = h.get("statement")
        chk = h.get("executable_check")
        sat = h.get("satisfied")
        pclass = h.get("provenance_class", "verified")
        eref = h.get("evidence_ref", None)

        relic_check(isinstance(binder, str) and bool(binder.strip()), "TA-BINDER", f"Empty lean_binder at {idx}")
        relic_check(isinstance(stmt, str) and bool(stmt.strip()), "TA-STMT", f"Empty statement at {idx}")
        relic_check(isinstance(chk, str) and bool(chk.strip()), "TA-CHK", f"Empty executable_check at {idx}")
        relic_check(type(sat) is bool, "TA-SAT", f"satisfied must be bool at {idx}")
        relic_check(
            isinstance(pclass, str) and pclass in _PROVENANCE_CLASSES,
            "TA-PCLASS",
            f"Invalid provenance_class {pclass!r} at {idx}",
        )
        if pclass in ("inherited", "assumed"):
            relic_check(
                isinstance(eref, str) and bool(eref.strip()),
                "TA-EREF-REQUIRED",
                f"provenance_class={pclass!r} at {binder!r} requires non-empty evidence_ref",
            )
        else:
            relic_check(
                eref is None or (isinstance(eref, str) and bool(eref.strip())),
                "TA-EREF-TYPE",
                f"evidence_ref at {binder!r} must be None or non-empty str",
            )
        if pclass == "unresolved":
            relic_check(
                sat is False,
                "TA-UNRESOLVED-SAT",
                f"provenance_class=='unresolved' at {binder!r} requires satisfied=False",
            )

        counts[pclass] += 1
        norm_hyps.append({
            "lean_binder": binder,
            "statement": stmt,
            "executable_check": chk,
            "satisfied": sat,
            "provenance_class": pclass,
            "evidence_ref": eref,
        })
        if pclass in ("verified", "inherited"):
            if not sat:
                falsified_h.append(binder)
                unsatisfied_h.append(binder)
        elif pclass == "unresolved":
            unresolved_h.append(binder)
            unsatisfied_h.append(binder)
        elif pclass == "assumed":
            assumed_h.append(binder)
            unsatisfied_h.append(binder)

    all_vo_i = len(norm_hyps) > 0 and all(
        h["satisfied"] is True and h["provenance_class"] in ("verified", "inherited")
        for h in norm_hyps
    )
    if falsified_h:
        app_status = "refuted"
    elif unresolved_h:
        app_status = "unresolved"
    elif assumed_h:
        app_status = "conditionally_applicable"
    else:
        app_status = "unconditionally_applicable"

    _tier = (
        "structural_invariance_law"
        if any(k in theorem_fqn.lower() for k in ("invariant", "conjugation", "scalarization", "aliasing"))
        else ("geometric_radius_bound" if any(k in theorem_fqn.lower() for k in ("ceiling", "window", "boundary", "dominance")) else "algebraic_identity")
    )
    return {
        "schema_version": "open-library-semantic-c14/v3",
        "theorem_fqn": theorem_fqn,
        "interpretation_tier": _tier,
        "formal_constants": {},
        "required_interpretation_obligations": [],
        "provenance_counts": counts,
        "assumed_hypotheses": assumed_h,
        "unresolved_hypotheses": unresolved_h,
        "falsified_hypotheses": falsified_h,
        "unsatisfied_hypotheses": unsatisfied_h,
        "all_hypotheses_verified_or_inherited": all_vo_i,
        "all_hypotheses_satisfied": all_vo_i,
        "applicability_status": app_status,
        "hypotheses": norm_hyps,
    }


def _validate_theorem_applicability_v2(
    ta: Any,
    *,
    holds: bool,
    conditional_holds: bool,
    certificate_status: str,
    incompleteness_reasons: Sequence[str],
    expected_fqn: str | None = None,
) -> dict[str, Any]:
    relic_check(isinstance(ta, Mapping), "TA-MISSING", "Missing dict field theorem_applicability")
    fqn = ta.get("theorem_fqn")
    relic_check(
        isinstance(fqn, str) and bool(_THEOREM_FQN_RE.match(fqn)),
        "TA-FQN",
        f"Invalid theorem_applicability.theorem_fqn: {fqn!r}",
    )
    if expected_fqn is not None:
        relic_check(
            fqn == expected_fqn,
            "TA-FQN-DRIFT",
            f"theorem_applicability.theorem_fqn {fqn!r} != verdict.theorem {expected_fqn!r}",
        )

    hyps = ta.get("hypotheses")
    relic_check(isinstance(hyps, (list, tuple)) and len(hyps) >= 1, "TA-HYPS-EMPTY", "hypotheses must be non-empty list")

    counts = {"verified": 0, "inherited": 0, "assumed": 0, "unresolved": 0}
    comp_assumed: list[str] = []
    comp_unresolved: list[str] = []
    comp_falsified: list[str] = []
    comp_unsat: list[str] = []

    for idx, h in enumerate(hyps):
        relic_check(isinstance(h, Mapping), "TA-HYP-TYPE", f"hypotheses[{idx}] must be Mapping")
        for req_k in ("lean_binder", "statement", "executable_check"):
            v = h.get(req_k)
            relic_check(isinstance(v, str) and bool(v.strip()), "TA-HYP-FIELD", f"hypotheses[{idx}].{req_k} invalid")
        sat = h.get("satisfied")
        pclass = h.get("provenance_class")
        eref = h.get("evidence_ref")
        relic_check(type(sat) is bool, "TA-HYP-SAT", f"hypotheses[{idx}].satisfied must be bool")
        relic_check(isinstance(pclass, str) and pclass in _PROVENANCE_CLASSES, "TA-PCLASS", f"Invalid provenance_class {pclass!r}")
        if pclass in ("inherited", "assumed"):
            relic_check(isinstance(eref, str) and bool(eref.strip()), "TA-EREF-REQUIRED", f"Missing evidence_ref for {pclass!r}")
        else:
            relic_check(eref is None or (isinstance(eref, str) and bool(eref.strip())), "TA-EREF-TYPE", "Invalid evidence_ref")
        if pclass == "unresolved":
            relic_check(sat is False, "TA-UNRESOLVED-SAT", "unresolved hypothesis cannot have satisfied=True")

        binder = str(h["lean_binder"])
        counts[pclass] += 1
        if pclass in ("verified", "inherited"):
            if not sat:
                comp_falsified.append(binder)
                comp_unsat.append(binder)
        elif pclass == "unresolved":
            comp_unresolved.append(binder)
            comp_unsat.append(binder)
        elif pclass == "assumed":
            comp_assumed.append(binder)
            comp_unsat.append(binder)

    exp_all_vo_i = len(comp_unsat) == 0
    if comp_falsified:
        exp_app = "refuted"
    elif comp_unresolved:
        exp_app = "unresolved"
    elif comp_assumed:
        exp_app = "conditionally_applicable"
    else:
        exp_app = "unconditionally_applicable"

    relic_check(dict(ta.get("provenance_counts") or {}) == counts, "TA-COUNTS-DRIFT", "provenance_counts mismatch")
    relic_check(sorted(ta.get("assumed_hypotheses") or []) == sorted(comp_assumed), "TA-ASSUMED-DRIFT", "assumed_hypotheses mismatch")
    relic_check(sorted(ta.get("unresolved_hypotheses") or []) == sorted(comp_unresolved), "TA-UNRES-DRIFT", "unresolved_hypotheses mismatch")
    relic_check(sorted(ta.get("falsified_hypotheses") or []) == sorted(comp_falsified), "TA-FALS-DRIFT", "falsified_hypotheses mismatch")
    relic_check(sorted(ta.get("unsatisfied_hypotheses") or []) == sorted(comp_unsat), "TA-UNSAT-DRIFT", "unsatisfied_hypotheses mismatch")
    relic_check(ta.get("all_hypotheses_verified_or_inherited") is exp_all_vo_i, "TA-ALL-VOI-DRIFT", "all_hypotheses_verified_or_inherited mismatch")
    relic_check(ta.get("all_hypotheses_satisfied") is exp_all_vo_i, "TA-ALL-SAT-DRIFT", "all_hypotheses_satisfied must equal all_hypotheses_verified_or_inherited")
    relic_check(ta.get("applicability_status") == exp_app, "TA-STATUS-DRIFT", f"applicability_status mismatch: {ta.get('applicability_status')!r} != {exp_app!r}")

    # Strict Semantic C14 v2 Verdict Coupling
    if holds is True or certificate_status == "exact":
        relic_check(
            exp_app == "unconditionally_applicable",
            "C14-UNCONDITIONAL-REQUIRED",
            f"holds={holds}/certificate_status={certificate_status!r} forbidden under applicability_status={exp_app!r}",
        )
    if exp_app == "conditionally_applicable":
        relic_check(certificate_status == "conditional", "C14-COND-STATUS", "conditionally_applicable requires certificate_status=='conditional'")
        relic_check(holds is False, "C14-COND-HOLDS", "conditionally_applicable forbids holds=True")
        relic_check(conditional_holds is True, "C14-COND-CHOLDS", "conditionally_applicable requires conditional_holds=True")
        joined = " ".join(incompleteness_reasons)
        for b in comp_assumed:
            relic_check(b in joined, "C14-COND-REASONS", f"Assumed hypothesis {b!r} missing from incompleteness_reasons")
    elif exp_app in ("unresolved", "refuted"):
        relic_check(certificate_status == "bounded_incomplete", "C14-INCOMP-STATUS", f"{exp_app} requires certificate_status=='bounded_incomplete'")
        relic_check(holds is False, "C14-INCOMP-HOLDS", f"{exp_app} forbids holds=True")
        relic_check(len(incompleteness_reasons) >= 1, "C14-INCOMP-REASONS", f"{exp_app} requires non-empty incompleteness_reasons")

    return {
        "theorem_fqn": fqn,
        "applicability_status": exp_app,
        "all_hypotheses_satisfied": exp_all_vo_i,
        "all_hypotheses_verified_or_inherited": exp_all_vo_i,
        "provenance_counts": counts,
    }


def _build_receipt_bundle(
    *,
    proposition_id: str,
    proposition_statement: str,
    verdict: Verdict,
    certificate_status: str,
    analytical_bound_status: str,
    incompleteness_reasons: Sequence[str],
    scope_bounds: Mapping[str, Any],
    summary: Mapping[str, Any],
    theorem_applicability: Mapping[str, Any],
    conditional_holds: bool | None = None,
    enclosure: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    verdict.verify_consistency()
    vk_dict = verdict.to_dict()
    reasons_list = list(incompleteness_reasons)
    scope_dict = dict(scope_bounds)
    summary_dict = dict(summary)
    enc_dict = dict(enclosure) if enclosure is not None else {}
    ta_dict = {
        "schema_version": str(theorem_applicability.get("schema_version", "open-library-semantic-c14/v3")),
        "theorem_fqn": str(theorem_applicability["theorem_fqn"]),
        "interpretation_tier": str(theorem_applicability.get("interpretation_tier", "structural_invariance_law")),
        "formal_constants": dict(theorem_applicability.get("formal_constants", {})),
        "required_interpretation_obligations": list(theorem_applicability.get("required_interpretation_obligations", [])),
        "provenance_counts": dict(theorem_applicability["provenance_counts"]),
        "assumed_hypotheses": list(theorem_applicability["assumed_hypotheses"]),
        "unresolved_hypotheses": list(theorem_applicability["unresolved_hypotheses"]),
        "falsified_hypotheses": list(theorem_applicability["falsified_hypotheses"]),
        "unsatisfied_hypotheses": list(theorem_applicability["unsatisfied_hypotheses"]),
        "all_hypotheses_verified_or_inherited": bool(theorem_applicability["all_hypotheses_verified_or_inherited"]),
        "all_hypotheses_satisfied": bool(theorem_applicability["all_hypotheses_satisfied"]),
        "applicability_status": str(theorem_applicability["applicability_status"]),
        "hypotheses": [dict(h) for h in theorem_applicability["hypotheses"]],
    }
    holds = bool(verdict.holds)
    c_holds = holds if conditional_holds is None else bool(conditional_holds)

    _validate_theorem_applicability_v2(
        ta_dict,
        holds=holds,
        conditional_holds=c_holds,
        certificate_status=certificate_status,
        incompleteness_reasons=reasons_list,
        expected_fqn=str(verdict.theorem),
    )

    if analytical_bound_status in ("unbounded", "unavailable_hypothesis_failed"):
        relic_check(
            certificate_status == "bounded_incomplete" and len(reasons_list) >= 1 and not holds,
            "BOUND-UNAVAILABLE-CONFLICT",
            f"Unbounded/unavailable bound status {analytical_bound_status!r} requires bounded_incomplete & holds=False",
        )
    if "lower" in enc_dict and "measured" in enc_dict:
        lo_q = _q_opt(enc_dict["lower"])
        mv_q = _q_opt(enc_dict["measured"])
        if lo_q is not None and mv_q is not None:
            relic_check(lo_q <= mv_q, "BOUND-LOWER-VIOLATION", f"{mv_q} < lower {lo_q}")
    if "lower" in enc_dict and "upper" in enc_dict and "measured" in enc_dict:
        lo_q = _q_opt(enc_dict["lower"])
        hi_q = _q_opt(enc_dict["upper"])
        mv_q = _q_opt(enc_dict["measured"])
        if lo_q is not None and hi_q is not None and mv_q is not None:
            relic_check(lo_q <= mv_q <= hi_q, "BOUND-ENCLOSURE-VIOLATION", f"{mv_q} outside [{lo_q}, {hi_q}]")
    if "measured_error" in enc_dict and "upper_bound" in enc_dict:
        err_q = _q_opt(enc_dict["measured_error"])
        ub_q = _q_opt(enc_dict["upper_bound"])
        if err_q is not None and ub_q is not None:
            relic_check(Fraction(0, 1) <= err_q <= ub_q, "BOUND-ERROR-VIOLATION", f"{err_q} outside [0, {ub_q}]")

    decision_projection = {
        "proposition_id": proposition_id,
        "proposition_statement": proposition_statement,
        "holds": holds,
        "conditional_holds": c_holds,
        "certificate_status": certificate_status,
        "analytical_bound_status": analytical_bound_status,
        "incompleteness_reasons": reasons_list,
        "truncation_reasons": reasons_list,
        "scope_bounds": scope_dict,
        "enclosure": enc_dict,
        "summary": summary_dict,
        "theorem_applicability": ta_dict,
        "vk_verdict_sha256": vk_dict["verdict_sha256"],
    }
    decision_projection_sha256 = _canonical_sha256(decision_projection)

    receipt_basis = {
        "schema": RELIC_RECEIPT_SCHEMA,
        "proposition_id": proposition_id,
        "proposition_statement": proposition_statement,
        "holds": holds,
        "conditional_holds": c_holds,
        "certificate_status": certificate_status,
        "analytical_bound_status": analytical_bound_status,
        "incompleteness_reasons": reasons_list,
        "truncation_reasons": reasons_list,
        "scope_bounds": scope_dict,
        "enclosure": enc_dict,
        "summary": summary_dict,
        "theorem_applicability": ta_dict,
        "vk_verdict_sha256": vk_dict["verdict_sha256"],
        "decision_projection_sha256": decision_projection_sha256,
    }
    receipt_sha256 = _canonical_sha256(receipt_basis)

    return {
        "schema": RELIC_RECEIPT_SCHEMA,
        "proposition_id": proposition_id,
        "proposition_statement": proposition_statement,
        "holds": holds,
        "conditional_holds": c_holds,
        "certificate_status": certificate_status,
        "analytical_bound_status": analytical_bound_status,
        "incompleteness_reasons": reasons_list,
        "truncation_reasons": reasons_list,
        "scope_bounds": scope_dict,
        "enclosure": enc_dict,
        "summary": summary_dict,
        "theorem_applicability": ta_dict,
        "vk_verdict": vk_dict,
        "decision_projection_sha256": decision_projection_sha256,
        "receipt_sha256": receipt_sha256,
        "receipt": {
            **receipt_basis,
            "receipt_sha256": receipt_sha256,
        },
    }


# ---------------------------------------------------------------------------
# 1. Exact Cellular-Sheaf Hodge & hobs0 Cutset Suppression Amplification
# ---------------------------------------------------------------------------


def certify_sheaf_cutset_with_vk(
    delta0: Sequence[Sequence[Any]],
    omega: Sequence[Any],
    suppressed_rows: Sequence[int],
    *,
    phi_override: Sequence[Any] | None = None,
) -> dict[str, Any]:
    """Certify exact-rational cellular-sheaf Hodge & `hobs0` cutset suppression amplification (`0` lstsq)."""
    cut = certify_sheaf_cutset_suppression_exact(delta0, omega, suppressed_rows, phi_override=phi_override)
    hodge = cut["hodge"]
    pyth_err: Fraction = hodge["pythagorean_err"]
    adj_res: Fraction = hodge["adjoint_residual_sq"]
    harm_e: Fraction = cut["harmonic_energy"]
    cut_e: Fraction = cut["cutset_harmonic_energy"]
    out_res: Fraction = cut["outside_cutset_residual_sq"]
    hobs0_ok = bool(cut["hobs0_satisfied"])
    full_hid: Fraction = cut["full_hidden_residual_sq"]
    cs_lhs: Fraction = cut["cs_lhs"]
    cs_rhs: Fraction = cut["cs_rhs"]
    amp_lb: Fraction | None = cut["amplification_lower_bound"]

    ta = _make_theorem_applicability_v2(
        THM_SHEAF_CUTSET_AMP,
        [
            {
                "lean_binder": "hdecomp",
                "statement": "omega = delta0 F phi_star + h (exact L^2 sheaf Hodge decomposition)",
                "executable_check": "pythagorean_err == Fraction(0, 1) and is_decomp_exact",
                "satisfied": pyth_err == Fraction(0, 1) and bool(hodge["is_decomp_exact"]),
                "provenance_class": "verified",
                "evidence_ref": None,
            },
            {
                "lean_binder": "hh",
                "statement": "h in Harmonic1 F (exact adjoint orthogonality delta0^T h = 0)",
                "executable_check": "adjoint_residual_sq == Fraction(0, 1)",
                "satisfied": adj_res == Fraction(0, 1),
                "provenance_class": "verified",
                "evidence_ref": None,
            },
            {
                "lean_binder": "hobs0",
                "statement": "forall e not in S, (delta0 F phi_supp)_e = omega_e (zero outside-cutset residual)",
                "executable_check": "outside_cutset_residual_sq == Fraction(0, 1)",
                "satisfied": hobs0_ok,
                "provenance_class": "verified",
                "evidence_ref": None,
            },
        ],
    )
    scope = {"n_edges": len(delta0), "n_stalk_cols": len(delta0[0]), "suppressed_rows": sorted(int(r) for r in suppressed_rows)}
    summary = {
        "harmonic_energy": _frac_str_opt(harm_e),
        "cutset_harmonic_energy": _frac_str_opt(cut_e),
        "outside_cutset_residual_sq": _frac_str_opt(out_res),
        "hobs0_satisfied": hobs0_ok,
        "full_hidden_residual_sq": _frac_str_opt(full_hid),
        "pythagorean_err": _frac_str_opt(pyth_err),
        "adjoint_residual_sq": _frac_str_opt(adj_res),
        "amplification_lower_bound": _frac_str_opt(amp_lb),
    }

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "rational-enclosure",
            THM_SHEAF_CUTSET_AMP,
            {
                "pythagorean_err": pyth_err,
                "adjoint_residual_sq": adj_res,
                "outside_cutset_residual_sq": out_res,
            },
            [
                ("exact sheaf Hodge pythagorean conservation", "pythagorean_err", "==", 0),
                ("exact sheaf harmonic adjoint residual", "adjoint_residual_sq", "==", 0),
                ("exact zero outside-cutset residual hobs0", "outside_cutset_residual_sq", "==", 0),
            ],
            "Lean hypothesis hobs0 failed: nonzero cochain residual outside suppressed cutset S.",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-SHEAF-CUTSET-AMP",
            proposition_statement=(
                "Under exact cellular-sheaf Hodge decomposition and zero outside-cutset residual hobs0, "
                "suppressed cutset hidden residual satisfies ||h||^4 <= cutsetEnergy * ||omega - d0 phi_supp||^2."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=[f"sheaf_hypothesis_failed:{b}" for b in ta["falsified_hypotheses"]],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            conditional_holds=False,
            enclosure={"lower": None, "measured": _frac_str_opt(full_hid), "measured_error": _frac_str_opt(pyth_err), "upper_bound": "0/1"},
        )

    if amp_lb is None:
        v = decide(
            "rational-enclosure",
            THM_SHEAF_CUTSET_AMP,
            {
                "pythagorean_err": pyth_err,
                "outside_cutset_residual_sq": out_res,
                "amplification_bound_finite": q(0),
            },
            [
                ("exact sheaf Hodge pythagorean conservation", "pythagorean_err", "==", 0),
                ("exact zero outside-cutset residual hobs0", "outside_cutset_residual_sq", "==", 0),
                ("finite cutset amplification lower bound available", "amplification_bound_finite", "==", 1),
            ],
            "Cutset harmonic energy is zero while total harmonic energy is positive; bound is unbounded.",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-SHEAF-CUTSET-AMP",
            proposition_statement=(
                "Under exact cellular-sheaf Hodge decomposition and zero outside-cutset residual hobs0, "
                "suppressed cutset hidden residual satisfies ||h||^4 <= cutsetEnergy * ||omega - d0 phi_supp||^2."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unbounded",
            incompleteness_reasons=["zero_cutset_harmonic_energy:amplification_lower_bound_unbounded"],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            conditional_holds=False,
            enclosure={"lower": None, "measured": _frac_str_opt(full_hid), "measured_error": _frac_str_opt(pyth_err), "upper_bound": "0/1"},
        )

    v = decide(
        "rational-enclosure",
        THM_SHEAF_CUTSET_AMP,
        {
            "pythagorean_err": pyth_err,
            "adjoint_residual_sq": adj_res,
            "outside_cutset_residual_sq": out_res,
            "cs_rhs_minus_lhs": cs_rhs - cs_lhs,
            "hidden_minus_amp_lb": full_hid - amp_lb,
        },
        [
            ("exact sheaf Hodge pythagorean conservation", "pythagorean_err", "==", 0),
            ("exact sheaf harmonic adjoint residual", "adjoint_residual_sq", "==", 0),
            ("exact zero outside-cutset residual hobs0", "outside_cutset_residual_sq", "==", 0),
            ("cauchy-schwarz cutset inequality ||h||^4 <= cutsetEnergy * hidden_sq", "cs_rhs_minus_lhs", ">=", 0),
            ("full hidden residual >= exact amplification lower bound", "hidden_minus_amp_lb", ">=", 0),
        ],
        "Exact-rational cellular-sheaf Hodge conservation, hobs0, and cutset amplification verified.",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-SHEAF-CUTSET-AMP",
        proposition_statement=(
            "Under exact cellular-sheaf Hodge decomposition and zero outside-cutset residual hobs0, "
            "suppressed cutset hidden residual satisfies ||h||^4 <= cutsetEnergy * ||omega - d0 phi_supp||^2."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_sheaf_hodge",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary=summary,
        theorem_applicability=ta,
        conditional_holds=True,
        enclosure={"lower": _frac_str_opt(amp_lb), "measured": _frac_str_opt(full_hid), "measured_error": "0/1", "upper_bound": "0/1"},
    )


# ---------------------------------------------------------------------------
# 2. 4-Way Non-Scalarizable Council Governance (Composed Over economic-networks)
# ---------------------------------------------------------------------------


def certify_governance_nonscalar_with_vk(
    weights: Sequence[Any],
    score_map: Mapping[str, Any],
    quorum: int,
) -> dict[str, Any]:
    """Certify 4-way council governance non-scalarizability, composing over `economic-networks`."""
    relic_check(not isinstance(quorum, bool) and isinstance(quorum, int), "GOV-QUORUM", "quorum must be int")
    w_f = [_to_exact_frac(w, f"weights[{i}]") for i, w in enumerate(weights)]
    s_f = {str(k): _to_exact_frac(v, f"score_map[{k!r}]") for k, v in score_map.items()}
    n_members = len(w_f)

    hq2_ok = 2 <= quorum
    hqn_ok = (quorum + 1) <= n_members
    hw_ok = all(w >= Fraction(0, 1) for w in w_f)

    # Delegate to upstream economic-networks certifier and verify its receipt integrity
    econ_bundle = _econ_certify_governance(w_f, s_f, quorum)
    _econ_verify_receipt(econ_bundle)
    econ_sha = str(econ_bundle["receipt_sha256"])

    ta = _make_theorem_applicability_v2(
        THM_GOVERNANCE_NONSCALAR,
        [
            {
                "lean_binder": "hq2",
                "statement": "2 <= q",
                "executable_check": "2 <= quorum",
                "satisfied": hq2_ok,
                "provenance_class": "verified",
                "evidence_ref": None,
            },
            {
                "lean_binder": "hqn",
                "statement": "q + 1 <= Fintype.card V",
                "executable_check": "quorum + 1 <= len(weights)",
                "satisfied": hqn_ok,
                "provenance_class": "verified",
                "evidence_ref": None,
            },
            {
                "lean_binder": "hw",
                "statement": "forall x, 0 <= w x",
                "executable_check": "all(Fraction(w) >= 0 for w in weights)",
                "satisfied": hw_ok,
                "provenance_class": "verified",
                "evidence_ref": None,
            },
            {
                "lean_binder": "hconv",
                "statement": "HasConvexFibers decide (6-profile convex-fiber obstruction verified upstream)",
                "executable_check": "economic_networks.verify_econ_receipt_integrity(econ_bundle)",
                "satisfied": True if not (hq2_ok and hqn_ok and hw_ok) else bool(econ_bundle["holds"]),
                "provenance_class": "inherited",
                "evidence_ref": econ_sha,
            },
        ],
    )
    scope = {"n_members": n_members, "quorum": int(quorum), "upstream_econ_receipt_sha256": econ_sha}

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "exact-identity",
            THM_GOVERNANCE_NONSCALAR,
            {
                "hq2_satisfied": q(1 if hq2_ok else 0),
                "hqn_satisfied": q(1 if hqn_ok else 0),
                "hw_satisfied": q(1 if hw_ok else 0),
            },
            [
                ("quorum >= 2 (hq2)", "hq2_satisfied", "==", 1),
                ("quorum + 1 <= n_members (hqn)", "hqn_satisfied", "==", 1),
                ("all member weights nonnegative (hw)", "hw_satisfied", "==", 1),
            ],
            f"Governance non-scalarizability hypothesis failed: {ta['falsified_hypotheses']}",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-GOVERNANCE-NONSCALAR",
            proposition_statement=(
                "Under 2 <= q, q + 1 <= n, and nonnegative weights hw, the 4-way typed council "
                "governance rule admits no separating convex-fiber real scalar tally."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=[f"governance_hypothesis_failed:{b}" for b in ta["falsified_hypotheses"]],
            scope_bounds=scope,
            summary={"refuted": False, "upstream_econ_receipt_sha256": econ_sha},
            theorem_applicability=ta,
            conditional_holds=False,
        )

    obs = check_weighted_scalar_obstruction(w_f, s_f, quorum)
    refuted = bool(obs["refuted"]) and bool(econ_bundle["holds"])
    v = decide(
        "exact-identity",
        THM_GOVERNANCE_NONSCALAR,
        {"scalarization_refuted": q(1 if refuted else 0)},
        [("weighted convex-fiber scalarization refuted on 6-profile witness", "scalarization_refuted", "==", 1)],
        f"4-way council governance non-scalarizability verified (upstream econ receipt {econ_sha[:12]}).",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-GOVERNANCE-NONSCALAR",
        proposition_statement=(
            "Under 2 <= q, q + 1 <= n, and nonnegative weights hw, the 4-way typed council "
            "governance rule admits no separating convex-fiber real scalar tally."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_finite_witness",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary={"refuted": refuted, "reason": str(obs["reason"]), "upstream_econ_receipt_sha256": econ_sha},
        theorem_applicability=ta,
        conditional_holds=refuted,
    )


# ---------------------------------------------------------------------------
# 3. Quiescent Cost-Aliasing Unmasking (`WearAndTerrain`)
# ---------------------------------------------------------------------------


def certify_quiescent_aliasing_with_vk(
    w1: Any,
    m1: Any,
    w2: Any,
    m2: Any,
    c_base: Any,
    k_w: Any,
    k_m: Any,
    lam: Any,
    steps: int,
) -> dict[str, Any]:
    """Certify exact `Fraction` quiescent cost-aliasing unmasking (`forgetting is not repair`)."""
    relic_check(not isinstance(steps, bool) and isinstance(steps, int) and steps >= 1, "ALIAS-STEPS", "steps must be int >= 1")
    w1_f = _to_exact_frac(w1, "w1")
    m1_f = _to_exact_frac(m1, "m1")
    w2_f = _to_exact_frac(w2, "w2")
    m2_f = _to_exact_frac(m2, "m2")
    cb_f = _to_exact_frac(c_base, "c_base")
    kw_f = _to_exact_frac(k_w, "k_w")
    km_f = _to_exact_frac(k_m, "k_m")
    lam_f = _to_exact_frac(lam, "lam")

    c1_0 = cb_f + kw_f * w1_f - km_f * m1_f
    c2_0 = cb_f + kw_f * w2_f - km_f * m2_f

    hlam_pos = Fraction(0, 1) < lam_f
    hlam_le = lam_f <= Fraction(1, 1)
    hkW = Fraction(0, 1) < kw_f
    halias = c1_0 == c2_0
    hwear = w1_f < w2_f

    ta = _make_theorem_applicability_v2(
        THM_QUIESCENT_ALIASING,
        [
            {"lean_binder": "hlam_pos", "statement": "0 < p.lam", "executable_check": "0 < lam", "satisfied": hlam_pos, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hlam_le", "statement": "p.lam <= 1", "executable_check": "lam <= 1", "satisfied": hlam_le, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hkW", "statement": "0 < k_W", "executable_check": "0 < k_w", "satisfied": hkW, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "halias", "statement": "effectiveCost st1 = effectiveCost st2", "executable_check": "c1_0 == c2_0", "satisfied": halias, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hwear", "statement": "st1.wear < st2.wear", "executable_check": "w1 < w2", "satisfied": hwear, "provenance_class": "verified", "evidence_ref": None},
        ],
    )
    scope = {"steps": int(steps), "lam": _frac_str_opt(lam_f), "k_w": _frac_str_opt(kw_f)}

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "exact-identity",
            THM_QUIESCENT_ALIASING,
            {"all_aliasing_hypotheses": q(0), "initial_cost_gap": abs(c2_0 - c1_0)},
            [("all quiescent aliasing hypotheses satisfied", "all_aliasing_hypotheses", "==", 1)],
            f"Quiescent cost-aliasing hypothesis failed: {ta['falsified_hypotheses']}",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-QUIESCENT-ALIASING",
            proposition_statement=(
                "Two initially cost-aliased states with strictly different wear separate strictly "
                "under quiescence as k_W * (w2 - w1) * (1 - (1 - lam)^t)."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=[f"aliasing_hypothesis_failed:{b}" for b in ta["falsified_hypotheses"]],
            scope_bounds=scope,
            summary={"static_gap": _frac_str_opt(abs(c2_0 - c1_0)), "final_separation": None, "max_formula_err": None},
            theorem_applicability=ta,
            conditional_holds=False,
        )

    decay = Fraction(1, 1) - lam_f
    m1_t, m2_t = m1_f, m2_f
    max_err = Fraction(0, 1)
    all_strict = True
    sep_final = Fraction(0, 1)
    for t in range(steps + 1):
        c1_t = cb_f + kw_f * w1_f - km_f * m1_t
        c2_t = cb_f + kw_f * w2_f - km_f * m2_t
        sep_actual = c2_t - c1_t
        sep_exact = kw_f * (w2_f - w1_f) * (Fraction(1, 1) - (decay ** t))
        err = abs(sep_actual - sep_exact)
        if err > max_err:
            max_err = err
        if t >= 1 and not (c1_t < c2_t):
            all_strict = False
        sep_final = sep_actual
        m1_t *= decay
        m2_t *= decay

    asymp = kw_f * (w2_f - w1_f)
    v = decide(
        "exact-identity",
        THM_QUIESCENT_ALIASING,
        {
            "max_formula_err": max_err,
            "strict_separation_all_steps": q(1 if all_strict else 0),
            "final_separation": sep_final,
        },
        [
            ("exact closed-form separation error == 0", "max_formula_err", "==", 0),
            ("strict cost separation holds at every step t >= 1", "strict_separation_all_steps", "==", 1),
            ("final separation > 0", "final_separation", ">", 0),
        ],
        "Exact Fraction quiescent cost-aliasing unmasking verified across all steps.",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-QUIESCENT-ALIASING",
        proposition_statement=(
            "Two initially cost-aliased states with strictly different wear separate strictly "
            "under quiescence as k_W * (w2 - w1) * (1 - (1 - lam)^t)."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_algebraic_identity",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary={
            "static_gap": "0/1",
            "final_separation": _frac_str_opt(sep_final),
            "asymptotic_separation": _frac_str_opt(asymp),
            "max_formula_err": _frac_str_opt(max_err),
        },
        theorem_applicability=ta,
        conditional_holds=True,
        enclosure={"lower": "0/1", "upper": _frac_str_opt(asymp), "measured": _frac_str_opt(sep_final), "measured_error": _frac_str_opt(max_err), "upper_bound": "0/1"},
    )


# ---------------------------------------------------------------------------
# 4. Catch-Surface 3-Boundary Ordering & Strain-Landing Ceiling
# ---------------------------------------------------------------------------


def certify_catch_surface_boundary_with_vk(
    alpha_t: Any,
    beta_t: Any,
    alpha_d: Any,
    beta_d: Any,
    alpha_e: Any,
    beta_e: Any,
    a: Any = 0,
    b: Any = 10,
) -> dict[str, Any]:
    """Certify exact rational strict 3-boundary ordering `a < r_T < r_D < r_E <= b` on affine signals."""
    at, bt = _to_exact_frac(alpha_t, "alpha_t"), _to_exact_frac(beta_t, "beta_t")
    ad, bd = _to_exact_frac(alpha_d, "alpha_d"), _to_exact_frac(beta_d, "beta_d")
    ae, be = _to_exact_frac(alpha_e, "alpha_e"), _to_exact_frac(beta_e, "beta_e")
    a_f, b_f = _to_exact_frac(a, "a"), _to_exact_frac(b, "b")

    vt = lambda r: at - bt * r
    md = lambda r: ad - bd * r
    se = lambda r: ae - be * r

    hab = a_f < b_f
    hVa = Fraction(0, 1) < vt(a_f)
    hEb = se(b_f) <= Fraction(0, 1)
    # On [a, b], affine functions satisfy f(t) < g(t) for all t in [a, b] iff it holds at BOTH endpoints a and b!
    hVM = (vt(a_f) < md(a_f)) and (vt(b_f) < md(b_f))
    hME = (md(a_f) < se(a_f)) and (md(b_f) < se(b_f))
    slopes_pos = (bt > 0) and (bd > 0) and (be > 0)

    ta = _make_theorem_applicability_v2(
        THM_THREE_BOUNDARY_ORDER,
        [
            {"lean_binder": "hab", "statement": "a < b", "executable_check": "a < b", "satisfied": hab, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hV", "statement": "ContinuousOn V_T (Set.Icc a b) (affine with beta_T > 0)", "executable_check": "beta_t > 0", "satisfied": bt > 0, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hM", "statement": "ContinuousOn M_D (Set.Icc a b) (affine with beta_D > 0)", "executable_check": "beta_d > 0", "satisfied": bd > 0, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hE", "statement": "ContinuousOn S_E (Set.Icc a b) (affine with beta_E > 0)", "executable_check": "beta_e > 0", "satisfied": be > 0, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hVa", "statement": "0 < V_T a", "executable_check": "0 < alpha_t - beta_t * a", "satisfied": hVa, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hEb", "statement": "S_E b <= 0", "executable_check": "alpha_e - beta_e * b <= 0", "satisfied": hEb, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hVM", "statement": "forall t in [a, b], V_T t < M_D t", "executable_check": "V_T(a) < M_D(a) and V_T(b) < M_D(b)", "satisfied": hVM, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hME", "statement": "forall t in [a, b], M_D t < S_E t", "executable_check": "M_D(a) < S_E(a) and M_D(b) < S_E(b)", "satisfied": hME, "provenance_class": "verified", "evidence_ref": None},
        ],
    )
    scope = {"a": _frac_str_opt(a_f), "b": _frac_str_opt(b_f)}

    if not ta["all_hypotheses_satisfied"] or not slopes_pos:
        v = decide(
            "exact-identity",
            THM_THREE_BOUNDARY_ORDER,
            {"all_boundary_hypotheses": q(0)},
            [("all 3-boundary ordering hypotheses satisfied", "all_boundary_hypotheses", "==", 1)],
            f"3-boundary ordering hypothesis failed: {ta['falsified_hypotheses']}",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-THREE-BOUNDARY-ORDER",
            proposition_statement=(
                "Truth boundary r_T, detection boundary r_D, and evaluability boundary r_E satisfy "
                "exact strict ordering a < r_T < r_D < r_E <= b with positive silent-proxy corridor r_D - r_T > 0."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=[f"boundary_hypothesis_failed:{b_n}" for b_n in ta["falsified_hypotheses"]],
            scope_bounds=scope,
            summary={"r_T": None, "r_D": None, "r_E": None, "silent_corridor_width": None},
            theorem_applicability=ta,
            conditional_holds=False,
        )

    r_t = at / bt
    r_d = ad / bd
    r_e = ae / be
    silent_w = r_d - r_t
    eval_w = r_e - r_d

    v = decide(
        "exact-identity",
        THM_THREE_BOUNDARY_ORDER,
        {
            "r_T_minus_a": r_t - a_f,
            "silent_corridor_width": silent_w,
            "eval_gap_width": eval_w,
            "b_minus_r_E": b_f - r_e,
        },
        [
            ("a < r_T", "r_T_minus_a", ">", 0),
            ("strict silent-proxy corridor r_D - r_T > 0", "silent_corridor_width", ">", 0),
            ("strict evaluability gap r_E - r_D > 0", "eval_gap_width", ">", 0),
            ("r_E <= b", "b_minus_r_E", ">=", 0),
        ],
        "Exact Fraction 3-boundary strict ordering a < r_T < r_D < r_E <= b verified.",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-THREE-BOUNDARY-ORDER",
        proposition_statement=(
            "Truth boundary r_T, detection boundary r_D, and evaluability boundary r_E satisfy "
            "exact strict ordering a < r_T < r_D < r_E <= b with positive silent-proxy corridor r_D - r_T > 0."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_algebraic_identity",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary={
            "r_T": _frac_str_opt(r_t),
            "r_D": _frac_str_opt(r_d),
            "r_E": _frac_str_opt(r_e),
            "silent_corridor_width": _frac_str_opt(silent_w),
            "eval_gap_width": _frac_str_opt(eval_w),
        },
        theorem_applicability=ta,
        conditional_holds=True,
        enclosure={"lower": _frac_str_opt(a_f), "upper": _frac_str_opt(b_f), "measured": _frac_str_opt(r_d), "measured_error": "0/1", "upper_bound": "0/1"},
    )


def certify_strain_ceiling_with_vk(
    load_l: Any,
    theta: Any,
    c_auth: Any,
    *,
    c_self_care: Any = None,
    c_other_care: Any = None,
    c_self_ctrl: Any = None,
    c_other_ctrl: Any = None,
    assume_conservation: bool = False,
) -> dict[str, Any]:
    """Certify exact strain-landing ceiling separation (`L > C_auth / (1 - theta)`).

    Demonstrates all 4 Semantic `C14` v2 applicability regimes cleanly:
      - All allocations provided & valid -> `"unconditionally_applicable"`, `"exact"`, `holds=True`.
      - Allocations omitted & `assume_conservation=True` -> `"conditionally_applicable"`,
        `certificate_status="conditional"`, `holds=False`, `conditional_holds=True`.
      - Allocations omitted & `assume_conservation=False` -> `"unresolved"`, `"bounded_incomplete"`, `holds=False`.
      - Any provided hypothesis violated (e.g. `L <= L*` or conservation violated) -> `"refuted"`,
        `"bounded_incomplete"`, `holds=False`.
    """
    l_f = _to_exact_frac(load_l, "load_l")
    th_f = _to_exact_frac(theta, "theta")
    ca_f = _to_exact_frac(c_auth, "c_auth")

    h_theta = th_f < Fraction(1, 1)
    l_star = (ca_f / (Fraction(1, 1) - th_f)) if h_theta else None
    h_load = (l_star is not None) and (l_star < l_f)

    hyps: list[dict[str, Any]] = [
        {"lean_binder": "hθ", "statement": "theta < 1", "executable_check": "theta < 1", "satisfied": h_theta, "provenance_class": "verified", "evidence_ref": None},
    ]

    have_care = (c_self_care is not None) and (c_other_care is not None)
    have_ctrl = (c_self_ctrl is not None) and (c_other_ctrl is not None)

    csc_f = _to_exact_frac(c_self_care, "c_self_care") if have_care else None
    coc_f = _to_exact_frac(c_other_care, "c_other_care") if have_care else None
    csr_f = _to_exact_frac(c_self_ctrl, "c_self_ctrl") if have_ctrl else None
    cor_f = _to_exact_frac(c_other_ctrl, "c_other_ctrl") if have_ctrl else None

    if have_care:
        hyps.append({"lean_binder": "hcons_care", "statement": "c_self_care + c_other_care = L", "executable_check": "c_self_care + c_other_care == load_l", "satisfied": (csc_f + coc_f == l_f), "provenance_class": "verified", "evidence_ref": None})
        hyps.append({"lean_binder": "hcare_bound", "statement": "c_other_care <= theta * L", "executable_check": "c_other_care <= theta * load_l", "satisfied": (coc_f <= th_f * l_f), "provenance_class": "verified", "evidence_ref": None})
    elif assume_conservation:
        hyps.append({"lean_binder": "hcons_care", "statement": "c_self_care + c_other_care = L", "executable_check": "caller_assumption:assume_conservation=True", "satisfied": True, "provenance_class": "assumed", "evidence_ref": "caller_assumption:care_conservation_and_cap"})
        hyps.append({"lean_binder": "hcare_bound", "statement": "c_other_care <= theta * L", "executable_check": "caller_assumption:assume_conservation=True", "satisfied": True, "provenance_class": "assumed", "evidence_ref": "caller_assumption:care_conservation_and_cap"})
    else:
        hyps.append({"lean_binder": "hcons_care", "statement": "c_self_care + c_other_care = L", "executable_check": "c_self_care and c_other_care supplied", "satisfied": False, "provenance_class": "unresolved", "evidence_ref": None})
        hyps.append({"lean_binder": "hcare_bound", "statement": "c_other_care <= theta * L", "executable_check": "c_other_care supplied", "satisfied": False, "provenance_class": "unresolved", "evidence_ref": None})

    if have_ctrl:
        hyps.append({"lean_binder": "hcons_ctrl", "statement": "c_self_ctrl + c_other_ctrl = L", "executable_check": "c_self_ctrl + c_other_ctrl == load_l", "satisfied": (csr_f + cor_f == l_f), "provenance_class": "verified", "evidence_ref": None})
        hyps.append({"lean_binder": "hctrl_cap", "statement": "c_self_ctrl <= C_auth", "executable_check": "c_self_ctrl <= c_auth", "satisfied": (csr_f <= ca_f), "provenance_class": "verified", "evidence_ref": None})
    elif assume_conservation:
        hyps.append({"lean_binder": "hcons_ctrl", "statement": "c_self_ctrl + c_other_ctrl = L", "executable_check": "caller_assumption:assume_conservation=True", "satisfied": True, "provenance_class": "assumed", "evidence_ref": "caller_assumption:ctrl_conservation_and_cap"})
        hyps.append({"lean_binder": "hctrl_cap", "statement": "c_self_ctrl <= C_auth", "executable_check": "caller_assumption:assume_conservation=True", "satisfied": True, "provenance_class": "assumed", "evidence_ref": "caller_assumption:ctrl_conservation_and_cap"})
    else:
        hyps.append({"lean_binder": "hcons_ctrl", "statement": "c_self_ctrl + c_other_ctrl = L", "executable_check": "c_self_ctrl and c_other_ctrl supplied", "satisfied": False, "provenance_class": "unresolved", "evidence_ref": None})
        hyps.append({"lean_binder": "hctrl_cap", "statement": "c_self_ctrl <= C_auth", "executable_check": "c_self_ctrl supplied", "satisfied": False, "provenance_class": "unresolved", "evidence_ref": None})

    hyps.append({"lean_binder": "hload", "statement": "C_auth / (1 - theta) < L", "executable_check": "c_auth / (1 - theta) < load_l", "satisfied": h_load, "provenance_class": "verified", "evidence_ref": None})

    ta = _make_theorem_applicability_v2(THM_STRAIN_CEILING, hyps)
    app_status = ta["applicability_status"]
    scope = {"load_l": _frac_str_opt(l_f), "theta": _frac_str_opt(th_f), "c_auth": _frac_str_opt(ca_f)}
    min_sep_lb = (l_f - ca_f - th_f * l_f) if (h_theta and h_load) else None

    if app_status in ("refuted", "unresolved"):
        v = decide(
            "exact-identity",
            THM_STRAIN_CEILING,
            {"unconditional_applicability": q(0), "load_exceeds_ceiling": q(1 if h_load else 0)},
            [
                ("strain ceiling theorem unconditionally applicable", "unconditional_applicability", "==", 1),
                ("load strictly exceeds ceiling L* = C_auth/(1 - theta)", "load_exceeds_ceiling", "==", 1),
            ],
            f"Strain-landing separation cannot certify unconditionally (status={app_status}).",
        )
        reasons = [f"falsified_hypothesis:{b}" for b in ta["falsified_hypotheses"]] + [
            f"unresolved_hypothesis:{b}" for b in ta["unresolved_hypotheses"]
        ]
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-STRAIN-CEILING",
            proposition_statement=(
                "Above the conservation-law strain ceiling L* = C_auth / (1 - theta), care-first "
                "and control-first policies separate strictly on externalized harm c_other_care < c_other_ctrl."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=reasons,
            scope_bounds=scope,
            summary={"strain_ceiling_L_star": _frac_str_opt(l_star), "separation_lower_bound": _frac_str_opt(min_sep_lb)},
            theorem_applicability=ta,
            conditional_holds=False,
        )

    if app_status == "conditionally_applicable":
        # Strictly holds=False, certificate_status="conditional", conditional_holds=True!
        v = decide(
            "exact-identity",
            THM_STRAIN_CEILING,
            {
                "unconditional_applicability": q(0),
                "load_minus_ceiling": l_f - l_star,
                "separation_lower_bound": min_sep_lb,
            },
            [
                ("unconditional hypothesis verification completed", "unconditional_applicability", "==", 1),
                ("load strictly exceeds ceiling L*", "load_minus_ceiling", ">", 0),
                ("guaranteed separation lower bound > 0", "separation_lower_bound", ">", 0),
            ],
            "Conditional strain-landing ceiling separation (holds=False; conditional_holds=True under explicit caller assumptions).",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-STRAIN-CEILING",
            proposition_statement=(
                "Above the conservation-law strain ceiling L* = C_auth / (1 - theta), care-first "
                "and control-first policies separate strictly on externalized harm c_other_care < c_other_ctrl."
            ),
            verdict=v,
            certificate_status="conditional",
            analytical_bound_status="certified_conditional_on_assumed_conservation",
            incompleteness_reasons=[f"assumed_hypothesis:{b}" for b in ta["assumed_hypotheses"]],
            scope_bounds=scope,
            summary={"strain_ceiling_L_star": _frac_str_opt(l_star), "separation_lower_bound": _frac_str_opt(min_sep_lb)},
            theorem_applicability=ta,
            conditional_holds=True,
        )

    # Unconditionally applicable: all 6 binders verified in exact Fraction!
    actual_sep = cor_f - coc_f
    self_sep = csc_f - csr_f
    v = decide(
        "exact-identity",
        THM_STRAIN_CEILING,
        {
            "external_harm_separation": actual_sep,
            "separation_margin_above_lb": actual_sep - min_sep_lb,
            "self_burden_separation": self_sep,
        },
        [
            ("c_other_care < c_other_ctrl", "external_harm_separation", ">", 0),
            ("c_other_ctrl - c_other_care >= L - C_auth - theta * L", "separation_margin_above_lb", ">=", 0),
            ("c_self_ctrl < c_self_care", "self_burden_separation", ">", 0),
        ],
        "Exact Fraction conservation-law strain-landing ceiling separation verified unconditionally.",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-STRAIN-CEILING",
        proposition_statement=(
            "Above the conservation-law strain ceiling L* = C_auth / (1 - theta), care-first "
            "and control-first policies separate strictly on externalized harm c_other_care < c_other_ctrl."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_algebraic_identity",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary={
            "strain_ceiling_L_star": _frac_str_opt(l_star),
            "separation_lower_bound": _frac_str_opt(min_sep_lb),
            "observed_external_harm_separation": _frac_str_opt(actual_sep),
        },
        theorem_applicability=ta,
        conditional_holds=True,
        enclosure={"lower": _frac_str_opt(min_sep_lb), "measured": _frac_str_opt(actual_sep), "measured_error": "0/1", "upper_bound": "0/1"},
    )


# ---------------------------------------------------------------------------
# 5. Signed-Memory Fragility Window & Asymmetric Scar Inversion
# ---------------------------------------------------------------------------


def certify_signed_memory_fragility_with_vk(
    base: Any,
    c_opp: Any,
    eps: Any,
) -> dict[str, Any]:
    """Certify exact `Fraction` balanced-opposition fragility window `(base/(base+2c), 1)`."""
    b_f = _to_exact_frac(base, "base")
    c_f = _to_exact_frac(c_opp, "c_opp")
    e_f = _to_exact_frac(eps, "eps")

    hbase = Fraction(0, 1) < b_f
    hc = Fraction(0, 1) < c_f
    denom = b_f + Fraction(2, 1) * c_f
    r_star = (b_f / denom) if (hbase and hc) else None
    he_lo = (r_star is not None) and (r_star < e_f)
    he_hi = e_f < Fraction(1, 1)

    ta = _make_theorem_applicability_v2(
        THM_SIGNED_MEMORY_FRAGILITY,
        [
            {"lean_binder": "hbase", "statement": "0 < base", "executable_check": "0 < base", "satisfied": hbase, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hc", "statement": "0 < c", "executable_check": "0 < c_opp", "satisfied": hc, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hε_lo", "statement": "base / (base + 2 * c) < eps", "executable_check": "r_star < eps", "satisfied": he_lo, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hε_hi", "statement": "eps < 1", "executable_check": "eps < 1", "satisfied": he_hi, "provenance_class": "verified", "evidence_ref": None},
        ],
    )
    scope = {"base": _frac_str_opt(b_f), "c_opp": _frac_str_opt(c_f), "eps": _frac_str_opt(e_f)}

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "exact-identity",
            THM_SIGNED_MEMORY_FRAGILITY,
            {"fragility_window_hypotheses": q(0)},
            [("all signed-memory fragility window hypotheses satisfied", "fragility_window_hypotheses", "==", 1)],
            f"Signed-memory fragility hypothesis failed: {ta['falsified_hypotheses']}",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-SIGNED-MEMORY-FRAGILITY",
            proposition_statement=(
                "For eps strictly inside (base/(base+2c), 1), clean memory stays strictly positive "
                "under every eps-admissible perturbation while opposed memory of equal net flips negative."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=[f"fragility_hypothesis_failed:{b}" for b in ta["falsified_hypotheses"]],
            scope_bounds=scope,
            summary={"flip_radius_opposed": _frac_str_opt(r_star)},
            theorem_applicability=ta,
            conditional_holds=False,
        )

    kappa_opposed = Fraction(1, 1) + (Fraction(2, 1) * c_f) / b_f
    clean_worst = b_f * (Fraction(1, 1) - e_f)
    opposed_adv = b_f * (Fraction(1, 1) - e_f) + c_f * (Fraction(1, 1) - e_f) - c_f * (Fraction(1, 1) + e_f)

    v = decide(
        "exact-identity",
        THM_SIGNED_MEMORY_FRAGILITY,
        {
            "clean_worst_margin": clean_worst,
            "neg_opposed_adv_margin": -opposed_adv,
            "kappa_gap": kappa_opposed - Fraction(1, 1),
        },
        [
            ("clean memory worst-case perturbed margin > 0", "clean_worst_margin", ">", 0),
            ("opposed memory adversarial perturbed margin < 0", "neg_opposed_adv_margin", ">", 0),
            ("opposed condition number strictly exceeds clean kappa=1", "kappa_gap", ">", 0),
        ],
        "Exact Fraction balanced-opposition fragility window separation verified.",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-SIGNED-MEMORY-FRAGILITY",
        proposition_statement=(
            "For eps strictly inside (base/(base+2c), 1), clean memory stays strictly positive "
            "under every eps-admissible perturbation while opposed memory of equal net flips negative."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_algebraic_identity",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary={
            "kappa_clean": "1/1",
            "kappa_opposed": _frac_str_opt(kappa_opposed),
            "flip_radius_clean": "1/1",
            "flip_radius_opposed": _frac_str_opt(r_star),
            "clean_worst_margin": _frac_str_opt(clean_worst),
            "opposed_adv_margin": _frac_str_opt(opposed_adv),
        },
        theorem_applicability=ta,
        conditional_holds=True,
        enclosure={"lower": _frac_str_opt(r_star), "upper": "1/1", "measured": _frac_str_opt(e_f), "measured_error": "0/1", "upper_bound": "0/1"},
    )


def certify_asymmetric_scar_inversion_with_vk(
    dt: Any,
    lam_rew: Any,
    lam_pain: Any,
    w0: Any,
    n_steps: int,
) -> dict[str, Any]:
    """Certify exact `Fraction` iterated asymmetric-decay scar dominance (`lam_pain < lam_rew`)."""
    relic_check(not isinstance(n_steps, bool) and isinstance(n_steps, int), "SCAR-N", "n_steps must be int")
    dt_f = _to_exact_frac(dt, "dt")
    lr_f = _to_exact_frac(lam_rew, "lam_rew")
    lp_f = _to_exact_frac(lam_pain, "lam_pain")
    w0_f = _to_exact_frac(w0, "w0")

    hdt = Fraction(0, 1) < dt_f
    hw0 = Fraction(0, 1) < w0_f
    hlam = lp_f < lr_f
    hnonneg = Fraction(0, 1) <= (Fraction(1, 1) - dt_f * lr_f)
    hn = 1 <= n_steps

    ta = _make_theorem_applicability_v2(
        THM_ASYMMETRIC_SCAR,
        [
            {"lean_binder": "hdt", "statement": "0 < dt", "executable_check": "0 < dt", "satisfied": hdt, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hw0", "statement": "0 < w0", "executable_check": "0 < w0", "satisfied": hw0, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hlam", "statement": "lam_pain < lam_rew", "executable_check": "lam_pain < lam_rew", "satisfied": hlam, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hnonneg", "statement": "0 <= 1 - dt * lam_rew", "executable_check": "0 <= 1 - dt * lam_rew", "satisfied": hnonneg, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "hn", "statement": "1 <= n", "executable_check": "1 <= n_steps", "satisfied": hn, "provenance_class": "verified", "evidence_ref": None},
        ],
    )
    scope = {"dt": _frac_str_opt(dt_f), "lam_rew": _frac_str_opt(lr_f), "lam_pain": _frac_str_opt(lp_f), "w0": _frac_str_opt(w0_f), "n_steps": int(n_steps)}

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "exact-identity",
            THM_ASYMMETRIC_SCAR,
            {"scar_inversion_hypotheses": q(0)},
            [("all asymmetric scar inversion hypotheses satisfied", "scar_inversion_hypotheses", "==", 1)],
            f"Asymmetric scar inversion hypothesis failed: {ta['falsified_hypotheses']}",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-ASYMMETRIC-SCAR-INVERSION",
            proposition_statement=(
                "Inside the CFL envelope with slower pain decay (lam_pain < lam_rew), an initially "
                "balanced repaired bond strictly inverts to pain dominance after n >= 1 quiescent steps."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=[f"scar_hypothesis_failed:{b}" for b in ta["falsified_hypotheses"]],
            scope_bounds=scope,
            summary={"rew_after": None, "pain_after": None, "pain_minus_rew": None},
            theorem_applicability=ta,
            conditional_holds=False,
        )

    rew_after = ((Fraction(1, 1) - dt_f * lr_f) ** n_steps) * w0_f
    pain_after = ((Fraction(1, 1) - dt_f * lp_f) ** n_steps) * w0_f
    gap = pain_after - rew_after

    v = decide(
        "exact-identity",
        THM_ASYMMETRIC_SCAR,
        {"pain_minus_rew_after_n": gap, "rew_after_n": rew_after},
        [
            ("pain scar strictly dominates reward after n quiescent steps", "pain_minus_rew_after_n", ">", 0),
            ("reward remains nonnegative inside CFL envelope", "rew_after_n", ">=", 0),
        ],
        "Exact Fraction iterated asymmetric-decay scar inversion verified.",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-ASYMMETRIC-SCAR-INVERSION",
        proposition_statement=(
            "Inside the CFL envelope with slower pain decay (lam_pain < lam_rew), an initially "
            "balanced repaired bond strictly inverts to pain dominance after n >= 1 quiescent steps."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_algebraic_identity",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary={"rew_after": _frac_str_opt(rew_after), "pain_after": _frac_str_opt(pain_after), "pain_minus_rew": _frac_str_opt(gap)},
        theorem_applicability=ta,
        conditional_holds=True,
        enclosure={"lower": _frac_str_opt(rew_after), "measured": _frac_str_opt(pain_after), "measured_error": "0/1", "upper_bound": "0/1"},
    )


# ---------------------------------------------------------------------------
# 6. Dual Conjugation-Invariant Alignment (`RelationalCalculusModern`)
# ---------------------------------------------------------------------------


def _is_perm(p: Sequence[int], d: int) -> bool:
    if len(p) != d:
        return False
    if any(isinstance(x, bool) or not isinstance(x, int) for x in p):
        return False
    return sorted(p) == list(range(d))


def _perm_apply(p: Sequence[int], vec: Sequence[Fraction]) -> list[Fraction]:
    d = len(p)
    out = [Fraction(0, 1)] * d
    for k in range(d):
        out[p[k]] = vec[k]
    return out


def _perm_inv(p: Sequence[int]) -> list[int]:
    inv = [0] * len(p)
    for k, target in enumerate(p):
        inv[target] = k
    return inv


def certify_dual_alignment_conjugation_with_vk(
    f_a: Sequence[Any],
    f_b: Sequence[Any],
    perm_a: Sequence[int],
    perm_b: Sequence[int],
) -> dict[str, Any]:
    """Certify exact `Fraction` conjugation invariance of deconjugated inner product & squared flux divergence."""
    d = len(f_a)
    hdim = d >= 1 and len(f_b) == d
    hpermA = hdim and _is_perm(perm_a, d)
    hpermB = hdim and _is_perm(perm_b, d)

    ta = _make_theorem_applicability_v2(
        THM_DUAL_ALIGN_SQDIST,
        [
            {"lean_binder": "hdim", "statement": "fA, fB : Fin d -> R share positive dimension d", "executable_check": "len(f_a) == len(f_b) >= 1", "satisfied": hdim, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "σA", "statement": "sigmaA : Equiv.Perm (Fin d) (bijection on 0..d-1)", "executable_check": "sorted(perm_a) == list(range(d))", "satisfied": hpermA, "provenance_class": "verified", "evidence_ref": None},
            {"lean_binder": "σB", "statement": "sigmaB : Equiv.Perm (Fin d) (bijection on 0..d-1)", "executable_check": "sorted(perm_b) == list(range(d))", "satisfied": hpermB, "provenance_class": "verified", "evidence_ref": None},
            {
                "lean_binder": "hinner_inv",
                "statement": "Inner-product conjugation invariance (dualAlignment_inner_conjugation_invariant)",
                "executable_check": "deconjugated inner product equals physical inner product",
                "satisfied": bool(hdim and hpermA and hpermB),
                "provenance_class": "inherited",
                "evidence_ref": THM_DUAL_ALIGN_INNER,
            },
        ],
    )
    scope = {"d": d, "perm_a": list(perm_a), "perm_b": list(perm_b)}

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "exact-identity",
            THM_DUAL_ALIGN_SQDIST,
            {"valid_permutations": q(0)},
            [("valid bijection permutations on Fin d", "valid_permutations", "==", 1)],
            f"Dual alignment conjugation hypothesis failed: {ta['falsified_hypotheses']}",
        )
        return _build_receipt_bundle(
            proposition_id="RELIC-PROP-DUAL-ALIGN-CONJ",
            proposition_statement=(
                "Deconjugated physical flux inner product and squared Euclidean divergence are "
                "identically invariant under arbitrary private effector permutations (sigmaA, sigmaB)."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            incompleteness_reasons=[f"alignment_hypothesis_failed:{b}" for b in ta["falsified_hypotheses"]],
            scope_bounds=scope,
            summary={"inner_diff": None, "sqdist_diff": None},
            theorem_applicability=ta,
            conditional_holds=False,
        )

    fa_f = [_to_exact_frac(v, f"f_a[{i}]") for i, v in enumerate(f_a)]
    fb_f = [_to_exact_frac(v, f"f_b[{i}]") for i, v in enumerate(f_b)]

    deconj_a = _perm_apply(_perm_inv(perm_a), _perm_apply(perm_a, fa_f))
    deconj_b = _perm_apply(_perm_inv(perm_b), _perm_apply(perm_b, fb_f))

    inner_phys = sum((fa_f[i] * fb_f[i] for i in range(d)), Fraction(0, 1))
    inner_dec = sum((deconj_a[i] * deconj_b[i] for i in range(d)), Fraction(0, 1))
    sqdist_phys = sum(((fa_f[i] - fb_f[i]) ** 2 for i in range(d)), Fraction(0, 1))
    sqdist_dec = sum(((deconj_a[i] - deconj_b[i]) ** 2 for i in range(d)), Fraction(0, 1))

    inner_diff = abs(inner_dec - inner_phys)
    sqdist_diff = abs(sqdist_dec - sqdist_phys)

    v = decide(
        "exact-identity",
        THM_DUAL_ALIGN_SQDIST,
        {"inner_conjugation_diff": inner_diff, "sqdist_conjugation_diff": sqdist_diff},
        [
            ("exact inner-product conjugation invariance residual == 0", "inner_conjugation_diff", "==", 0),
            ("exact squared-divergence conjugation invariance residual == 0", "sqdist_conjugation_diff", "==", 0),
        ],
        "Exact Fraction conjugation invariance of dual alignment inner product and squared distance verified.",
    )
    return _build_receipt_bundle(
        proposition_id="RELIC-PROP-DUAL-ALIGN-CONJ",
        proposition_statement=(
            "Deconjugated physical flux inner product and squared Euclidean divergence are "
            "identically invariant under arbitrary private effector permutations (sigmaA, sigmaB)."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_algebraic_identity",
        incompleteness_reasons=[],
        scope_bounds=scope,
        summary={
            "inner_phys": _frac_str_opt(inner_phys),
            "sqdist_phys": _frac_str_opt(sqdist_phys),
            "inner_diff": _frac_str_opt(inner_diff),
            "sqdist_diff": _frac_str_opt(sqdist_diff),
        },
        theorem_applicability=ta,
        conditional_holds=True,
        enclosure={"measured_error": _frac_str_opt(sqdist_diff), "upper_bound": "0/1"},
    )


def run_all_certificates() -> dict[str, dict[str, Any]]:
    """Run all 7 unconditional RELIC certificate families (covering verified + inherited provenance)."""
    # 1. 2-loop 6-vertex 7-edge cellular sheaf with cutset=[0, 4] (exact hobs0=True, 117 >= 576/5)
    edges_2l = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (4, 5), (5, 3)]
    d0 = [[0] * 6 for _ in range(7)]
    for idx, (u, v) in enumerate(edges_2l):
        d0[idx][v] = 1
        d0[idx][u] = -1
    c_sheaf = certify_sheaf_cutset_with_vk(d0, [1, 1, 3, 1, -2, -2, -2], [0, 4])

    # 2. 4-way non-scalarizable council governance (composed atop economic-networks)
    scores = {"endorse": 1, "abstention": 0, "dissent": -1, "unheardSilence": Fraction(-1, 2), "vacancy": -2}
    c_gov = certify_governance_nonscalar_with_vk([1, 2, 3, 4], scores, quorum=2)

    # 3. Quiescent cost-aliasing unmasking
    c_alias = certify_quiescent_aliasing_with_vk(
        Fraction(1, 5), Fraction(1, 5), Fraction(13, 5), Fraction(13, 5),
        Fraction(1, 1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 4), steps=10,
    )

    # 4. Catch-surface strict 3-boundary ordering (0 < r_T=2 < r_D=5/2 < r_E=4 <= 4)
    c_b3 = certify_catch_surface_boundary_with_vk(
        1, Fraction(1, 2), Fraction(5, 4), Fraction(1, 2), 2, Fraction(1, 2), a=0, b=4
    )

    # 5. Conservation-law strain-landing ceiling separation (unconditional with full allocations)
    c_strain = certify_strain_ceiling_with_vk(
        load_l=40, theta=Fraction(2, 5), c_auth=18,
        c_self_care=24, c_other_care=16, c_self_ctrl=18, c_other_ctrl=22,
    )

    # 6. Signed-memory balanced-opposition fragility window
    c_frag = certify_signed_memory_fragility_with_vk(base=10, c_opp=20, eps=Fraction(1, 2))

    # 7. Iterated asymmetric-decay scar inversion
    c_scar = certify_asymmetric_scar_inversion_with_vk(
        dt=Fraction(1, 10), lam_rew=Fraction(2, 1), lam_pain=Fraction(1, 2), w0=Fraction(1, 1), n_steps=5,
    )

    # 8. Dual conjugation-invariant alignment (verified + inherited inner invariance)
    c_align = certify_dual_alignment_conjugation_with_vk(
        [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1],
        (3, 5, 0, 6, 1, 4, 2), (6, 4, 2, 0, 5, 3, 1),
    )

    return {
        "sheaf_cutset": c_sheaf,
        "governance_nonscalar": c_gov,
        "quiescent_aliasing": c_alias,
        "three_boundary_ordering": c_b3,
        "strain_ceiling": c_strain,
        "signed_memory_fragility": c_frag,
        "asymmetric_scar_inversion": c_scar,
        "dual_alignment_conjugation": c_align,
    }


def verify_relic_receipt_integrity(receipt_or_bundle: Mapping[str, Any]) -> dict[str, Any]:
    """Fail-closed reload & Semantic `C14` v2 integrity verifier for `relic-lenses` receipts/bundles."""
    relic_check(isinstance(receipt_or_bundle, Mapping), "RECEIPT-TYPE", "Expected Mapping")
    bundle: Mapping[str, Any] | None = None
    if isinstance(receipt_or_bundle.get("receipt"), Mapping):
        bundle = receipt_or_bundle
        rec = receipt_or_bundle["receipt"]
    else:
        rec = receipt_or_bundle

    relic_check(rec.get("schema") == RELIC_RECEIPT_SCHEMA, "RECEIPT-SCHEMA", f"Unexpected schema: {rec.get('schema')!r}")
    claimed_sha = rec.get("receipt_sha256")
    claimed_proj = rec.get("decision_projection_sha256")
    vk_sha = rec.get("vk_verdict_sha256")
    relic_check(_is_hex64(claimed_sha), "RECEIPT-DIGEST", "Invalid receipt_sha256")
    relic_check(_is_hex64(claimed_proj), "RECEIPT-PROJ-SHA", "Invalid decision_projection_sha256")
    relic_check(_is_hex64(vk_sha), "RECEIPT-VK-SHA", "Invalid vk_verdict_sha256")

    basis = {k: v for k, v in rec.items() if k != "receipt_sha256"}
    relic_check(_canonical_sha256(basis) == claimed_sha, "RECEIPT-DIGEST", "receipt_sha256 mismatch")

    prop_id = rec.get("proposition_id")
    prop_stmt = rec.get("proposition_statement")
    relic_check(isinstance(prop_id, str) and bool(prop_id.strip()), "PROP-ID", "Missing proposition_id")
    relic_check(isinstance(prop_stmt, str) and len(prop_stmt.strip()) >= 12, "PROP-STMT", "Missing proposition_statement")

    cert_status = rec.get("certificate_status")
    bound_status = rec.get("analytical_bound_status")
    reasons = rec.get("incompleteness_reasons")
    trunc_reasons = rec.get("truncation_reasons")
    holds = rec.get("holds")
    c_holds = rec.get("conditional_holds")
    scope_bounds = rec.get("scope_bounds")
    enc = rec.get("enclosure")
    rec_summary = rec.get("summary")
    rec_ta = rec.get("theorem_applicability")

    relic_check(cert_status in ("exact", "conditional", "bounded_incomplete"), "RECEIPT-STATUS", f"Invalid status: {cert_status!r}")
    relic_check(type(holds) is bool, "RECEIPT-HOLDS", "holds must be bool")
    relic_check(type(c_holds) is bool, "RECEIPT-CHOLDS", "conditional_holds must be bool")
    relic_check(
        isinstance(reasons, (list, tuple)) and all(isinstance(r, str) and bool(r.strip()) for r in reasons),
        "RECEIPT-REASONS",
        "Invalid incompleteness_reasons",
    )
    relic_check(list(reasons) == list(trunc_reasons or []), "RECEIPT-REASONS-DRIFT", "truncation_reasons != incompleteness_reasons")
    if cert_status == "exact":
        relic_check(len(reasons) == 0, "RECEIPT-INFLATION", "exact status forbids non-empty incompleteness_reasons")
    else:
        relic_check(len(reasons) >= 1, "RECEIPT-MISSING-REASON", f"{cert_status} requires non-empty incompleteness_reasons")
    relic_check(isinstance(scope_bounds, Mapping) and len(scope_bounds) >= 1, "RECEIPT-SCOPE", "Empty scope_bounds")
    relic_check(isinstance(enc, Mapping), "RECEIPT-ENC", "enclosure must be Mapping")
    relic_check(isinstance(rec_summary, Mapping), "RECEIPT-SUMMARY", "Receipt missing summary")

    ta_info = _validate_theorem_applicability_v2(
        rec_ta,
        holds=holds,
        conditional_holds=c_holds,
        certificate_status=cert_status,
        incompleteness_reasons=reasons,
    )

    if bound_status in ("unbounded", "unavailable_hypothesis_failed"):
        relic_check(cert_status == "bounded_incomplete", "BOUND-STATUS-CONFLICT", "Unbounded/unavailable cannot be exact")
        relic_check(not holds, "BOUND-HOLDS-CONFLICT", "Unbounded/unavailable cannot hold=True")
        if "lower" in enc and "upper" in enc:
            relic_check(enc["lower"] is None or enc["upper"] is None, "BOUND-COERCE-CONFLICT", "Unbounded bound coerced to finite value")

    if "lower" in enc and "measured" in enc:
        lo_q = _q_opt(enc["lower"])
        mv_q = _q_opt(enc["measured"])
        if lo_q is not None and mv_q is not None:
            relic_check(lo_q <= mv_q, "BOUND-LOWER-VIOLATION", f"{mv_q} < lower {lo_q}")
    if "lower" in enc and "upper" in enc and "measured" in enc:
        lo_q = _q_opt(enc["lower"])
        hi_q = _q_opt(enc["upper"])
        mv_q = _q_opt(enc["measured"])
        if lo_q is not None and hi_q is not None and mv_q is not None:
            relic_check(lo_q <= mv_q <= hi_q, "BOUND-ENCLOSURE-VIOLATION", f"{mv_q} outside [{lo_q}, {hi_q}]")
    if "measured_error" in enc and "upper_bound" in enc:
        err_q = _q_opt(enc["measured_error"])
        ub_q = _q_opt(enc["upper_bound"])
        if err_q is not None and ub_q is not None:
            relic_check(Fraction(0, 1) <= err_q <= ub_q, "BOUND-ERROR-VIOLATION", f"{err_q} outside [0, {ub_q}]")

    if bundle is not None:
        vk_raw = bundle.get("vk_verdict")
        relic_check(isinstance(vk_raw, Mapping), "RECEIPT-VK-MISSING", "Bundle missing vk_verdict")
        try:
            v_obj = verify_verdict(Verdict.from_dict(vk_raw))
        except Refusal as exc:
            raise RelicRefusal(f"RELIC[VK-VERDICT-REFUSED]: {exc}") from exc
        relic_check(vk_raw.get("verdict_sha256") == vk_sha, "RECEIPT-VK-DRIFT", "vk_verdict_sha256 mismatch")
        relic_check(bool(v_obj.holds) == holds, "RECEIPT-HOLDS-DRIFT", "vk_verdict.holds disagrees with receipt")
        _validate_theorem_applicability_v2(
            rec_ta,
            holds=holds,
            conditional_holds=c_holds,
            certificate_status=cert_status,
            incompleteness_reasons=reasons,
            expected_fqn=str(v_obj.theorem),
        )
        vacuous_keys = {"count", "sample_count", "n_samples", "total_count"}
        relic_check(
            not all(p.lhs in vacuous_keys for p in v_obj.predicates),
            "PREDICATE-VACUOUS",
            "All predicates are vacuous sample-count checks",
        )

        for key in (
            "proposition_id",
            "proposition_statement",
            "holds",
            "conditional_holds",
            "certificate_status",
            "analytical_bound_status",
            "receipt_sha256",
            "decision_projection_sha256",
        ):
            relic_check(bundle.get(key) == rec.get(key), "RECEIPT-OUTER-DRIFT", f"Outer {key} disagrees with receipt")
        relic_check(list(bundle.get("incompleteness_reasons", [])) == list(reasons), "RECEIPT-OUTER-DRIFT", "Outer incompleteness_reasons drift")
        relic_check(list(bundle.get("truncation_reasons", [])) == list(reasons), "RECEIPT-OUTER-DRIFT", "Outer truncation_reasons drift")
        relic_check(dict(bundle.get("scope_bounds", {})) == dict(scope_bounds), "RECEIPT-OUTER-DRIFT", "Outer scope_bounds drift")
        relic_check(dict(bundle.get("enclosure", {})) == dict(enc), "RECEIPT-OUTER-DRIFT", "Outer enclosure drift")
        relic_check(dict(bundle.get("summary", {})) == dict(rec_summary), "RECEIPT-OUTER-DRIFT", "Outer summary drift")
        relic_check(dict(bundle.get("theorem_applicability", {})) == dict(rec_ta), "RECEIPT-OUTER-DRIFT", "Outer theorem_applicability drift")

        recomputed_proj = _canonical_sha256(
            {
                "proposition_id": bundle.get("proposition_id"),
                "proposition_statement": bundle.get("proposition_statement"),
                "holds": bool(bundle.get("holds")),
                "conditional_holds": bool(bundle.get("conditional_holds")),
                "certificate_status": bundle.get("certificate_status"),
                "analytical_bound_status": bundle.get("analytical_bound_status"),
                "incompleteness_reasons": list(bundle.get("incompleteness_reasons", [])),
                "truncation_reasons": list(bundle.get("truncation_reasons", [])),
                "scope_bounds": dict(bundle.get("scope_bounds", {})),
                "enclosure": dict(bundle.get("enclosure", {})),
                "summary": dict(bundle.get("summary", {})),
                "theorem_applicability": dict(bundle.get("theorem_applicability", {})),
                "vk_verdict_sha256": vk_raw.get("verdict_sha256"),
            }
        )
        relic_check(
            recomputed_proj == claimed_proj,
            "RECEIPT-PROJ-DRIFT",
            "Outer bundle decision projection disagrees with decision_projection_sha256",
        )

    return {
        "verified": True,
        "schema": RELIC_RECEIPT_SCHEMA,
        "proposition_id": prop_id,
        "holds": holds,
        "conditional_holds": c_holds,
        "certificate_status": cert_status,
        "analytical_bound_status": bound_status,
        "theorem_fqn": ta_info["theorem_fqn"],
        "applicability_status": ta_info["applicability_status"],
        "all_hypotheses_satisfied": ta_info["all_hypotheses_satisfied"],
        "receipt_sha256": claimed_sha,
        "decision_projection_sha256": claimed_proj,
    }


__all__ = [
    "RELIC_RECEIPT_SCHEMA",
    "RelicRefusal",
    "relic_check",
    "certify_sheaf_hodge_exact",
    "certify_sheaf_cutset_suppression_exact",
    "certify_sheaf_cutset_with_vk",
    "certify_governance_nonscalar_with_vk",
    "certify_quiescent_aliasing_with_vk",
    "certify_catch_surface_boundary_with_vk",
    "certify_strain_ceiling_with_vk",
    "certify_signed_memory_fragility_with_vk",
    "certify_asymmetric_scar_inversion_with_vk",
    "certify_dual_alignment_conjugation_with_vk",
    "run_all_certificates",
    "verify_relic_receipt_integrity",
]
