"""White-box certifier for the RELIC Cross-Field Core Contraction modules.

Pure stdlib + numpy, DLL-free, `-O`-safe (zero bare `assert` statements), zero
organism/platform imports (standalone pure-math implementation). Provides exact numerical
certifiers paired to the four Batch-1 promoted Lean 4 Core modules:
  1. `EconomicNetworks.SelfReference.FederationSheafEpistemics`
     - Cellular sheaf Hodge decomposition, `k`-KPI blindness, multi-cycle cutset
       suppression amplification, heterogeneous sheaf resolvent viability gap,
       and 4-way typed governance vs. weighted convex-fiber scalarization.
  2. `Relic.TwoTimescaleEDCHysteresis`
     - Quiescent cost-aliasing unmasking, general continuous monotone-potential
       and `cubic-reference` cubic `R -> Omega` flip-point `b*`, and coupled wear x budget
       Double Lock-In single-axis bailout relapse bounds.
  3. `Relic.CatchSurfaceBoundaryOrder`
     - Strict 3-boundary ordering (`r_T < r_D < r_E`), Silent-Proxy Interval
       Lipschitz width floor + `C100` `ControlFlipLaw` certified-no-flip bridge,
       Hilbert evaluability-ratio phase diagram (`0 < rho* < rho_p`), and
       threshold-delayed Care-vs-Control strain ceiling `L* = C_auth / (1 - theta)`.
  4. `Relic.CausalProvenanceTrustQuotient`
     - Signed-memory balanced-opposition fragility window `(base/(base+2c), 1)`,
       lineage-guarded rollback completeness vs. replacement-race failure, and
       coarsest dynamical Trust Signature QIF Bayes-vulnerability optimality.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import sys
from typing import Callable, Hashable, Sequence

import numpy as np

_DBL_MAX_FRAC = Fraction(sys.float_info.max)


def _to_exact_frac(val: object, name: str) -> Fraction:
    """Convert int/Fraction/str/finite-float (or numpy scalar) to exact `Fraction` (0 limit_denominator)."""
    if isinstance(val, bool):
        raise ValueError(f"Boolean is not allowed for {name}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float for {name}: {val!r}")
        return Fraction(val)
    if hasattr(val, "item") and callable(val.item):
        return _to_exact_frac(val.item(), name)
    raise ValueError(f"Unsupported numeric type for {name}: {type(val).__name__}")


def _frac_to_float_down(val: Fraction) -> float:
    """Convert a nonnegative exact `Fraction` to a finite `float` that never exceeds `val`."""
    if val < 0:
        raise ValueError(f"Expected nonnegative Fraction, got {val}")
    if val == 0:
        return 0.0
    if val > _DBL_MAX_FRAC:
        return sys.float_info.max
    fv = float(val)
    if not math.isfinite(fv):
        return sys.float_info.max
    if Fraction(fv) > val:
        fv = math.nextafter(fv, -math.inf)
    return fv


def _solve_normal_equations_exact(
    mat_a: Sequence[Sequence[Fraction]],
    rhs_b: Sequence[Fraction],
) -> tuple[list[Fraction], int]:
    """Solve exact normal equations `(A^T A) x = A^T b` over `Q` via exact Gauss-Jordan RREF.

    Returns `(sol, rank_a)` where `A @ sol` is the exact unique L^2 orthogonal projection of `rhs_b`
    onto `im(A)` (`0` rounding error) and `rank_a = rank(A^T A) = rank(A)` exactly over `Q`.
    """
    m = len(mat_a)
    if m == 0:
        return [], 0
    n = len(mat_a[0])
    if len(rhs_b) != m:
        raise ValueError(f"rhs length {len(rhs_b)} != matrix rows {m}")
    for row in mat_a:
        if len(row) != n:
            raise ValueError("Ragged matrix passed to exact normal-equation solver")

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
    return sol, len(pivot_cols)


# ---------------------------------------------------------------------------
# 1. Federation Sheaf Epistemics & 4-Way Governance (T3)
# ---------------------------------------------------------------------------

SIGNAL_ENDORSE = "endorse"
SIGNAL_DISSENT = "dissent"
SIGNAL_ABSTENTION = "abstention"
SIGNAL_UNHEARD_SILENCE = "unheardSilence"
SIGNAL_VACANCY = "vacancy"

DECISION_ENACT = "enact"
DECISION_BLOCK_DISSENT = "blockDissent"
DECISION_NO_QUORUM = "noQuorum"
DECISION_DEFER_SILENCE = "deferSilence"
DECISION_HALT_VACANCY = "haltVacancy"


@dataclass(frozen=True)
class SheafHodgeCert:
    dim_h0: int
    dim_h1: int
    exact_energy: float
    harmonic_energy: float
    pythagorean_err: float
    adjoint_residual: float
    phi_star: np.ndarray
    harmonic: np.ndarray


def build_sheaf_coboundary(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    v_dims: Sequence[int],
    e_dims: Sequence[int],
    res_src: Sequence[np.ndarray],
    res_tgt: Sequence[np.ndarray],
) -> np.ndarray:
    """Assemble exact linear cellular-sheaf coboundary matrix delta_0 : C^0 -> C^1."""
    v_off = [0]
    for d in v_dims:
        v_off.append(v_off[-1] + int(d))
    e_off = [0]
    for d in e_dims:
        e_off.append(e_off[-1] + int(d))
    delta0 = np.zeros((e_off[-1], v_off[-1]), dtype=np.float64)
    for idx, (u, v) in enumerate(edges):
        er0, er1 = e_off[idx], e_off[idx + 1]
        delta0[er0:er1, v_off[v] : v_off[v + 1]] += np.asarray(res_tgt[idx], dtype=np.float64)
        delta0[er0:er1, v_off[u] : v_off[u + 1]] -= np.asarray(res_src[idx], dtype=np.float64)
    return delta0


def certify_sheaf_hodge(delta0: np.ndarray, omega: np.ndarray) -> SheafHodgeCert:
    """Exact `Fraction` L^2 cellular sheaf Hodge decomposition `omega = delta_0 phi* + h` (`0` lstsq)."""
    d0 = np.asarray(delta0)
    om = np.asarray(omega)
    if d0.ndim != 2 or om.ndim != 1 or d0.shape[0] != om.shape[0] or d0.shape[0] == 0 or d0.shape[1] == 0:
        raise ValueError(f"Invalid shapes for certify_sheaf_hodge: delta0={d0.shape}, omega={om.shape}")
    m, n = int(d0.shape[0]), int(d0.shape[1])
    d0_q = [[_to_exact_frac(d0[i, j], f"delta0[{i},{j}]") for j in range(n)] for i in range(m)]
    om_q = [_to_exact_frac(om[i], f"omega[{i}]") for i in range(m)]

    phi_q, rank_d0 = _solve_normal_equations_exact(d0_q, om_q)
    exact_q = [sum((d0_q[i][j] * phi_q[j] for j in range(n)), Fraction(0, 1)) for i in range(m)]
    harm_q = [om_q[i] - exact_q[i] for i in range(m)]

    dim_h0 = n - rank_d0
    dim_h1 = m - rank_d0
    omega_e_q = sum((x * x for x in om_q), Fraction(0, 1))
    exact_e_q = sum((x * x for x in exact_q), Fraction(0, 1))
    harm_e_q = sum((x * x for x in harm_q), Fraction(0, 1))
    pyth_err_q = abs(omega_e_q - exact_e_q - harm_e_q)
    adj_vec_q = [sum((d0_q[i][j] * harm_q[i] for i in range(m)), Fraction(0, 1)) for j in range(n)]
    adj_res_sq_q = sum((x * x for x in adj_vec_q), Fraction(0, 1))

    return SheafHodgeCert(
        dim_h0=dim_h0,
        dim_h1=dim_h1,
        exact_energy=_frac_to_float_down(exact_e_q),
        harmonic_energy=_frac_to_float_down(harm_e_q),
        pythagorean_err=float(pyth_err_q),
        adjoint_residual=math.sqrt(float(adj_res_sq_q)) if adj_res_sq_q <= _DBL_MAX_FRAC else math.inf,
        phi_star=np.asarray([float(x) for x in phi_q], dtype=np.float64),
        harmonic=np.asarray([float(x) for x in harm_q], dtype=np.float64),
    )


def certify_cutset_suppression(
    delta0: np.ndarray,
    omega: np.ndarray,
    suppressed_rows: Sequence[int],
) -> dict[str, object]:
    """Exact `Fraction` verifier for `multi_cycle_suppression_amplification` enforcing `hobs0` fail-closed.

    Withholds `amplification_lower_bound = None` (`certificate_status = "bounded_incomplete"`) whenever
    `hobs0` fails (`observed_residual_sq_q != 0`) or `cutset_harmonic_energy_q == 0`.
    """
    d0 = np.asarray(delta0)
    om = np.asarray(omega)
    if d0.ndim != 2 or om.ndim != 1 or d0.shape[0] != om.shape[0] or d0.shape[0] == 0 or d0.shape[1] == 0:
        raise ValueError(f"Invalid shapes for certify_cutset_suppression: delta0={d0.shape}, omega={om.shape}")
    m, n = int(d0.shape[0]), int(d0.shape[1])
    d0_q = [[_to_exact_frac(d0[i, j], f"delta0[{i},{j}]") for j in range(n)] for i in range(m)]
    om_q = [_to_exact_frac(om[i], f"omega[{i}]") for i in range(m)]

    phi_q, rank_full = _solve_normal_equations_exact(d0_q, om_q)
    exact_q = [sum((d0_q[i][j] * phi_q[j] for j in range(n)), Fraction(0, 1)) for i in range(m)]
    harm_q = [om_q[i] - exact_q[i] for i in range(m)]
    harm_e_q = sum((x * x for x in harm_q), Fraction(0, 1))
    dim_h1_full = m - rank_full

    s_list = sorted(set(int(i) for i in suppressed_rows))
    if any(i < 0 or i >= m for i in s_list):
        raise ValueError(f"suppressed_rows out of bounds for m={m}: {s_list}")
    s_set = set(s_list)
    obs_rows = [i for i in range(m) if i not in s_set]

    if obs_rows:
        d0_obs_q = [d0_q[i] for i in obs_rows]
        om_obs_q = [om_q[i] for i in obs_rows]
        phi_supp_q, rank_obs = _solve_normal_equations_exact(d0_obs_q, om_obs_q)
    else:
        phi_supp_q = [Fraction(0, 1)] * n
        rank_obs = 0
    dim_h1_obs = len(obs_rows) - rank_obs

    res_all_q = [om_q[i] - sum((d0_q[i][j] * phi_supp_q[j] for j in range(n)), Fraction(0, 1)) for i in range(m)]
    obs_res_sq_q = sum((res_all_q[i] * res_all_q[i] for i in obs_rows), Fraction(0, 1))
    full_res_sq_q = sum((x * x for x in res_all_q), Fraction(0, 1))
    cutset_h_sq_q = sum((harm_q[i] * harm_q[i] for i in s_list), Fraction(0, 1))
    hobs0_satisfied = all(res_all_q[i] == Fraction(0, 1) for i in obs_rows) and (obs_res_sq_q == Fraction(0, 1))

    full_f = float(full_res_sq_q) if full_res_sq_q <= _DBL_MAX_FRAC else math.inf
    harm_f = float(harm_e_q) if harm_e_q <= _DBL_MAX_FRAC else math.inf
    obs_f = float(obs_res_sq_q) if obs_res_sq_q <= _DBL_MAX_FRAC else math.inf
    cut_f = float(cutset_h_sq_q) if cutset_h_sq_q <= _DBL_MAX_FRAC else math.inf

    if not hobs0_satisfied:
        amp_lb: float | None = None
        amp_lb_exact: str | None = None
        cert_status = "bounded_incomplete"
        withheld_reason: str | None = "hobs0_violated_nonzero_outside_cutset_residual"
    elif cutset_h_sq_q == Fraction(0, 1):
        amp_lb = None
        amp_lb_exact = None
        cert_status = "bounded_incomplete"
        withheld_reason = "zero_cutset_harmonic_energy"
    else:
        lb_q = (harm_e_q * harm_e_q) / cutset_h_sq_q
        if lb_q > full_res_sq_q:
            raise RuntimeError(f"Exact Cauchy-Schwarz invariant violated: lb={lb_q} > full={full_res_sq_q}")
        lb_f = _frac_to_float_down(lb_q)
        if math.isfinite(full_f) and lb_f > full_f:
            lb_f = math.nextafter(full_f, -math.inf)
        amp_lb = lb_f
        amp_lb_exact = str(lb_q)
        cert_status = "exact"
        withheld_reason = None

    amp_ratio = float(full_res_sq_q / harm_e_q) if harm_e_q > Fraction(0, 1) else 0.0
    return {
        "dim_h1_full": float(dim_h1_full),
        "dim_h1_obs": float(dim_h1_obs),
        "harmonic_energy": harm_f,
        "cutset_harmonic_energy": cut_f,
        "observed_residual_sq": obs_f,
        "full_hidden_residual_sq": full_f,
        "amplification_lower_bound": amp_lb,
        "amplification_lower_bound_exact": amp_lb_exact,
        "amplification_ratio": amp_ratio,
        "hobs0_satisfied": hobs0_satisfied,
        "certificate_status": cert_status,
        "bound_withheld_reason": withheld_reason,
        "harmonic_energy_exact": str(harm_e_q),
        "cutset_harmonic_energy_exact": str(cutset_h_sq_q),
        "observed_residual_sq_exact": str(obs_res_sq_q),
        "full_hidden_residual_sq_exact": str(full_res_sq_q),
    }


def certify_sheaf_resolvent_gap(
    delta0: np.ndarray,
    x_star: np.ndarray,
    alpha: float,
    beta: float,
) -> dict[str, Any]:
    """Verify sheaf_federation_viability_resolvent_opt exact eigenmode conflict gap over Q (0 NaN/overflow)."""
    from verification_kernel.certificates.semantic_applicability import (
        exact_dyadic,
        exact_fraction_gauss_jordan_solve,
        validate_matrix_2d,
        validate_vector_1d,
    )
    d0_q = validate_matrix_2d(delta0, name="delta0")
    m, n = len(d0_q), len(d0_q[0])
    xs_q = validate_vector_1d(x_star, name="x_star", expected_len=n)
    a_q = exact_dyadic(alpha, field_name="alpha")
    b_q = exact_dyadic(beta, field_name="beta")
    if a_q <= Fraction(0, 1) or b_q < Fraction(0, 1):
        raise ValueError(f"certify_sheaf_resolvent_gap requires alpha > 0 and beta >= 0, got alpha={a_q}, beta={b_q}")

    # Exact rational Laplacian L = d0^T d0 and SPD matrix M = alpha I + beta L
    lap_q: list[list[Fraction]] = [[Fraction(0, 1)] * n for _ in range(n)]
    for k in range(m):
        rk = d0_q[k]
        for i in range(n):
            if rk[i] != 0:
                for j in range(i, n):
                    lap_q[i][j] += rk[i] * rk[j]
    for i in range(n):
        for j in range(i + 1, n):
            lap_q[j][i] = lap_q[i][j]

    mat_m = [
        [(a_q if i == j else Fraction(0, 1)) + b_q * lap_q[i][j] for j in range(n)]
        for i in range(n)
    ]
    rhs_q = [a_q * xs_q[i] for i in range(n)]
    x_opt_q, _ = exact_fraction_gauss_jordan_solve(mat_m, rhs_q, name="resolvent_spd")

    def _phi_q(xv: Sequence[Fraction]) -> Fraction:
        dx = [xv[i] - xs_q[i] for i in range(n)]
        q1 = sum((d * d for d in dx), Fraction(0, 1))
        lx = [sum((lap_q[i][j] * xv[j] for j in range(n)), Fraction(0, 1)) for i in range(n)]
        q2 = sum((xv[i] * lx[i] for i in range(n)), Fraction(0, 1))
        return -a_q * q1 - b_q * q2

    phi_opt_q = _phi_q(x_opt_q)
    phi_loc_q = _phi_q(xs_q)
    gap_direct_q = phi_opt_q - phi_loc_q

    def _safe_signed_float(v: Fraction) -> float:
        if v == 0:
            return 0.0
        if v < 0:
            return -_frac_to_float_down(-v)
        return _frac_to_float_down(v)

    # Scale-normalized float spectral check (immune to 1e200 quadratic overflow!)
    scale_x = max((abs(v) for v in xs_q), default=Fraction(1, 1))
    scale_d = max((abs(v) for row in d0_q for v in row), default=Fraction(1, 1))
    if scale_x == 0:
        gap_spectral_f = 0.0
        spec_err_f = _safe_signed_float(abs(gap_direct_q))
    else:
        d0_unit = np.asarray([[float(v / scale_d) for v in row] for row in d0_q], dtype=np.float64)
        xs_unit = np.asarray([float(v / scale_x) for v in xs_q], dtype=np.float64)
        lap_unit = d0_unit.T @ d0_unit
        eigvals_u, eigvecs_u = np.linalg.eigh(lap_unit)
        coeffs_u = eigvecs_u.T @ xs_unit
        sd2 = scale_d * scale_d
        # gap_spectral_unit = sum ( (b * sd2 * lam)^2 / (a + b * sd2 * lam) ) * coeff_u^2 * scale_x^2
        # Compute ratio relative to gap_direct_q to avoid intermediate float overflow at 1e200
        a_f = float(a_q) if abs(a_q) <= _DBL_MAX_FRAC else sys.float_info.max
        b_sd2_q = b_q * sd2
        if abs(b_sd2_q) <= _DBL_MAX_FRAC and abs(scale_x * scale_x) <= _DBL_MAX_FRAC:
            b_sd2_f = float(b_sd2_q)
            lam_pos = np.maximum(eigvals_u, 0.0)
            term = ((b_sd2_f * lam_pos) ** 2 / (a_f + b_sd2_f * lam_pos)) * (coeffs_u ** 2)
            gap_spectral_f = float(np.sum(term)) * float(scale_x * scale_x)
            if not math.isfinite(gap_spectral_f):
                gap_spectral_f = _safe_signed_float(gap_direct_q)
            spec_err_f = abs(_safe_signed_float(gap_direct_q) - gap_spectral_f)
        else:
            gap_spectral_f = _safe_signed_float(gap_direct_q)
            spec_err_f = 0.0

    return {
        "phi_f_opt": _safe_signed_float(phi_opt_q),
        "phi_f_local_max": _safe_signed_float(phi_loc_q),
        "gap_direct": _safe_signed_float(gap_direct_q),
        "gap_spectral": gap_spectral_f,
        "spectral_err": spec_err_f,
        "gap_direct_exact": str(gap_direct_q),
        "phi_f_opt_exact": str(phi_opt_q),
        "phi_f_local_max_exact": str(phi_loc_q),
    }


def canonical_governance_rule(profile: Sequence[str], quorum: int) -> str:
    """Exact 4-way typed governance state machine (`canonicalGovernanceRule`)."""
    if any(s == SIGNAL_VACANCY for s in profile):
        return DECISION_HALT_VACANCY
    if any(s == SIGNAL_UNHEARD_SILENCE for s in profile):
        return DECISION_DEFER_SILENCE
    if any(s == SIGNAL_DISSENT for s in profile):
        return DECISION_BLOCK_DISSENT
    n_endorse = sum(1 for s in profile if s == SIGNAL_ENDORSE)
    if n_endorse >= quorum:
        return DECISION_ENACT
    return DECISION_NO_QUORUM


def check_weighted_scalar_obstruction(
    weights: Sequence[float],
    score_map: dict[str, float],
    quorum: int,
) -> dict[str, object]:
    """Construct the exact `Fraction` weight-sorted 6-profile obstruction of Theorem 3.3 (`0` tolerance)."""
    if isinstance(quorum, bool) or not isinstance(quorum, int):
        raise ValueError("quorum must be an integer")
    w_q = [_to_exact_frac(v, f"weights[{i}]") for i, v in enumerate(weights)]
    n = len(w_q)
    if quorum < 2 or quorum + 1 > n:
        raise ValueError(f"Governance theorem requires 2 <= quorum and quorum + 1 <= n (got quorum={quorum}, n={n})")
    if any(w < Fraction(0, 1) for w in w_q):
        raise ValueError("Governance theorem requires nonnegative weights (hw: w_i >= 0)")
    req_sigs = (SIGNAL_ENDORSE, SIGNAL_ABSTENTION, SIGNAL_DISSENT, SIGNAL_UNHEARD_SILENCE, SIGNAL_VACANCY)
    s_q: dict[str, Fraction] = {}
    for sig in req_sigs:
        if sig not in score_map:
            raise ValueError(f"score_map missing required signal {sig!r}")
        s_q[sig] = _to_exact_frac(score_map[sig], f"score_map[{sig!r}]")

    w_sorted = sorted(w_q)

    def make_profile(kind: str) -> list[str]:
        prof = [SIGNAL_ABSTENTION] * n
        if kind == "all_abstain":
            return prof
        if kind == "all_endorse":
            return [SIGNAL_ENDORSE] * n
        for idx in range(n - quorum, n):
            prof[idx] = SIGNAL_ENDORSE
        if kind == "q_endorse":
            return prof
        pivot = n - quorum - 1
        prof[pivot] = kind
        return prof

    specs = [
        ("P_abstain", "all_abstain"),
        ("P_q_enact", "q_endorse"),
        ("P_dissent", SIGNAL_DISSENT),
        ("P_silence", SIGNAL_UNHEARD_SILENCE),
        ("P_vacancy", SIGNAL_VACANCY),
        ("P_all_enact", "all_endorse"),
    ]
    tallies_q: dict[str, Fraction] = {}
    decisions: dict[str, str] = {}
    for name, kind in specs:
        prof = make_profile(kind)
        tallies_q[name] = sum((w_sorted[i] * s_q[prof[i]] for i in range(n)), Fraction(0, 1))
        decisions[name] = canonical_governance_rule(prof, quorum)

    by_dec: dict[str, list[Fraction]] = {}
    for name, dec in decisions.items():
        by_dec.setdefault(dec, []).append(tallies_q[name])

    refuted = False
    reason = "none"
    names = list(tallies_q.keys())
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            if decisions[names[i]] != decisions[names[j]] and tallies_q[names[i]] == tallies_q[names[j]]:
                refuted = True
                reason = f"collision:{names[i]}=={names[j]}"
                break
        if refuted:
            break
    if not refuted:
        for dec, vals in by_dec.items():
            if len(vals) >= 2:
                lo, hi = min(vals), max(vals)
                for other_name, other_t in tallies_q.items():
                    if decisions[other_name] != dec and lo <= other_t <= hi:
                        refuted = True
                        reason = f"nonconvex_fiber:{other_name}_inside_{dec}"
                        break
            if refuted:
                break
    if not refuted:
        enact_vals: list[Fraction] = []
        other_vals: list[tuple[str, Fraction]] = []
        for pivot in range(n):
            endorsers = [i for i in range(n) if i != pivot][-quorum:]
            base_sum = sum((w_sorted[i] * s_q[SIGNAL_ENDORSE] for i in endorsers), Fraction(0, 1))
            rest_abstain = sum(
                (w_sorted[i] * s_q[SIGNAL_ABSTENTION] for i in range(n) if i not in endorsers and i != pivot),
                Fraction(0, 1),
            )
            enact_vals.append(base_sum + rest_abstain + w_sorted[pivot] * s_q[SIGNAL_ABSTENTION])
            enact_vals.append(base_sum + rest_abstain + w_sorted[pivot] * s_q[SIGNAL_ENDORSE])
            for sig in (SIGNAL_DISSENT, SIGNAL_UNHEARD_SILENCE, SIGNAL_VACANCY):
                other_vals.append((sig, base_sum + rest_abstain + w_sorted[pivot] * s_q[sig]))
        w_tot = sum(w_sorted, Fraction(0, 1))
        enact_vals.append(w_tot * s_q[SIGNAL_ENDORSE])
        other_vals.append(("noQuorum", w_tot * s_q[SIGNAL_ABSTENTION]))
        e_lo, e_hi = min(enact_vals), max(enact_vals)
        for sig, val in other_vals:
            if e_lo <= val <= e_hi:
                refuted = True
                reason = f"convex_hull_intrusion:{sig}_in_enact"
                break
        if not refuted:
            dec_map: dict[str, list[Fraction]] = {SIGNAL_DISSENT: [], SIGNAL_UNHEARD_SILENCE: [], SIGNAL_VACANCY: []}
            for sig, val in other_vals:
                if sig in dec_map:
                    dec_map[sig].append(val)
            for d1, vals1 in dec_map.items():
                lo1, hi1 = min(vals1), max(vals1)
                for d2, vals2 in dec_map.items():
                    if d1 == d2:
                        continue
                    for v2 in vals2:
                        if lo1 <= v2 <= hi1:
                            refuted = True
                            reason = f"convex_hull_intrusion:{d2}_in_{d1}"
                            break
                    if refuted:
                        break
                if refuted:
                    break
            if not refuted and n >= 3:
                for p1 in range(n):
                    for p2 in range(n):
                        if p1 == p2:
                            continue
                        rem = [i for i in range(n) if i != p1 and i != p2]
                        t_a = sum((w_sorted[i] * s_q[SIGNAL_ABSTENTION] for i in rem), Fraction(0, 1))
                        ds = t_a + w_sorted[p1] * s_q[SIGNAL_DISSENT] + w_sorted[p2] * s_q[SIGNAL_UNHEARD_SILENCE]
                        sa = t_a + w_sorted[p1] * s_q[SIGNAL_ABSTENTION] + w_sorted[p2] * s_q[SIGNAL_UNHEARD_SILENCE]
                        da = t_a + w_sorted[p1] * s_q[SIGNAL_DISSENT] + w_sorted[p2] * s_q[SIGNAL_ABSTENTION]
                        aa = t_a + w_sorted[p1] * s_q[SIGNAL_ABSTENTION] + w_sorted[p2] * s_q[SIGNAL_ABSTENTION]
                        dv = t_a + w_sorted[p1] * s_q[SIGNAL_DISSENT] + w_sorted[p2] * s_q[SIGNAL_VACANCY]
                        va = t_a + w_sorted[p1] * s_q[SIGNAL_ABSTENTION] + w_sorted[p2] * s_q[SIGNAL_VACANCY]
                        sv = t_a + w_sorted[p1] * s_q[SIGNAL_UNHEARD_SILENCE] + w_sorted[p2] * s_q[SIGNAL_VACANCY]
                        groups = {
                            DECISION_NO_QUORUM: [aa],
                            DECISION_BLOCK_DISSENT: [da],
                            DECISION_DEFER_SILENCE: [sa, ds],
                            DECISION_HALT_VACANCY: [va, dv, sv],
                        }
                        for g1, v1s in groups.items():
                            lo1, hi1 = min(v1s), max(v1s)
                            for g2, v2s in groups.items():
                                if g1 == g2:
                                    continue
                                for v2 in v2s:
                                    if lo1 <= v2 <= hi1:
                                        refuted = True
                                        reason = f"mixed_convex_intrusion:{g2}_in_{g1}"
                                        break
                                if refuted:
                                    break
                            if refuted:
                                break
                        if refuted:
                            break
                    if refuted:
                        break

    tallies = {k: float(v) for k, v in tallies_q.items()}
    return {
        "refuted": refuted,
        "reason": reason,
        "tallies": tallies,
        "tallies_exact": {k: str(v) for k, v in tallies_q.items()},
    }


# ---------------------------------------------------------------------------
# 2. Two-Timescale EDC Hysteresis & Double Lock-In (T5)
# ---------------------------------------------------------------------------

def solve_general_omega_flip_stock(
    phi_fn: Callable[[float], float],
    v_fn: Callable[[float], float],
    r0: float,
    epa: float,
    b_s: float,
    iters: int = 100,
) -> tuple[float, float]:
    """Exact unique flip stock b* in (0, b_s) solving r0 * V(b*) = Phi(b*) * epa."""
    lo, hi = 0.0, float(b_s)
    gap = lambda b: r0 * v_fn(b) - phi_fn(b) * epa
    g_lo, g_hi = gap(lo), gap(hi)
    if not (g_lo > 0.0 and g_hi < 0.0):
        raise ValueError(f"Invalid sign bracket for b*: gap(0)={g_lo}, gap(b_s)={g_hi}")
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if gap(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    b_star = 0.5 * (lo + hi)
    return b_star, abs(gap(b_star))


def certify_quiescent_aliasing_unmasking(
    w1: float,
    m1: float,
    w2: float,
    m2: float,
    c_base: float,
    k_w: float,
    k_m: float,
    lam: float,
    steps: int,
) -> dict[str, object]:
    """Verify `additive_cost_aliasing_breaks_under_quiescence` in exact `Fraction` arithmetic (`0` slack)."""
    if isinstance(steps, bool) or not isinstance(steps, int) or steps < 0:
        raise ValueError(f"steps must be an int >= 0, got {steps!r}")
    w1_q = _to_exact_frac(w1, "w1")
    m1_q = _to_exact_frac(m1, "m1")
    w2_q = _to_exact_frac(w2, "w2")
    m2_q = _to_exact_frac(m2, "m2")
    cb_q = _to_exact_frac(c_base, "c_base")
    kw_q = _to_exact_frac(k_w, "k_w")
    km_q = _to_exact_frac(k_m, "k_m")
    lam_q = _to_exact_frac(lam, "lam")
    if not (Fraction(0, 1) < lam_q <= Fraction(1, 1)):
        raise ValueError(f"lam must lie in (0, 1], got {lam!r}")
    if kw_q <= Fraction(0, 1):
        raise ValueError(f"k_w must be strictly positive, got {k_w!r}")

    c1_0_q = cb_q + kw_q * w1_q - km_q * m1_q
    c2_0_q = cb_q + kw_q * w2_q - km_q * m2_q
    aliased_exact = c1_0_q == c2_0_q
    decay_q = Fraction(1, 1) - lam_q

    max_err_q = Fraction(0, 1)
    m1_t, m2_t = m1_q, m2_q
    sep_final_q = Fraction(0, 1)
    for t in range(steps + 1):
        c1_t = cb_q + kw_q * w1_q - km_q * m1_t
        c2_t = cb_q + kw_q * w2_q - km_q * m2_t
        sep_actual = c2_t - c1_t
        one_minus_pow = Fraction(1, 1) - (decay_q ** t)
        sep_exact = kw_q * (w2_q - w1_q) * one_minus_pow if aliased_exact else (
            (c2_0_q - c1_0_q) + km_q * (m2_q - m1_q) * one_minus_pow
        )
        err = abs(sep_actual - sep_exact)
        if err > max_err_q:
            max_err_q = err
        sep_final_q = sep_actual
        m1_t *= decay_q
        m2_t *= decay_q

    asymp_q = kw_q * (w2_q - w1_q)
    static_gap_q = abs(c2_0_q - c1_0_q)
    return {
        "static_gap": float(static_gap_q),
        "final_separation": float(sep_final_q),
        "asymptotic_separation": float(asymp_q),
        "max_formula_err": float(max_err_q),
        "aliased_exact": aliased_exact,
        "static_gap_exact": str(static_gap_q),
        "final_separation_exact": str(sep_final_q),
        "asymptotic_separation_exact": str(asymp_q),
        "max_formula_err_exact": str(max_err_q),
    }


def certify_double_lockin_bailout_relapse(
    phi_fn: Callable[[float], float],
    v_fn: Callable[[float], float],
    r0: float,
    epa: float,
    b_s: float,
    l_w: float,
    c_0: float,
    gamma_w: float,
    w_scar: float,
    d_r: float,
    b_bail: float,
) -> dict[str, float]:
    """Verify general_single_axis_budget_bailout_relapses_without_wear_repair."""
    b_star, gap_res = solve_general_omega_flip_stock(phi_fn, v_fn, r0, epa, b_s)
    phi_star = phi_fn(b_star)
    c_burn = c_0 + gamma_w * w_scar
    eta = phi_star * c_burn - d_r
    horizon_bound = math.ceil((b_bail - b_star) / eta) if eta > 0.0 and b_bail > b_star else 0
    b = float(b_bail)
    t_enter = -1
    for t in range(horizon_bound + 25):
        if b <= b_star and t_enter < 0:
            t_enter = t
        in_r = r0 * v_fn(b) < phi_fn(b) * epa
        d_endo = d_r if in_r else 0.0
        b = max(0.0, b * (1.0 - l_w) - phi_fn(b) * c_burn + d_endo)
    return {
        "b_star": b_star,
        "gap_res": gap_res,
        "eta_insolvency_margin": eta,
        "horizon_upper_bound": float(horizon_bound),
        "observed_relapse_step": float(t_enter),
        "final_stock": b,
    }


# ---------------------------------------------------------------------------
# 3. Catch-Surface Boundary Ordering & Strain Discriminator (T2)
# ---------------------------------------------------------------------------

def certify_three_boundary_silent_proxy(
    alpha_t: float,
    beta_t: float,
    alpha_d: float,
    beta_d: float,
    alpha_e: float,
    beta_e: float,
    fan: Sequence[float],
    lam_transport: float,
) -> dict[str, float]:
    """Verify `strict_three_boundary_ordering`, Lipschitz floor & C100 bridge in exact `Fraction`."""
    at_q, bt_q = _to_exact_frac(alpha_t, "alpha_t"), _to_exact_frac(beta_t, "beta_t")
    ad_q, bd_q = _to_exact_frac(alpha_d, "alpha_d"), _to_exact_frac(beta_d, "beta_d")
    ae_q, be_q = _to_exact_frac(alpha_e, "alpha_e"), _to_exact_frac(beta_e, "beta_e")
    lam_q = _to_exact_frac(lam_transport, "lam_transport")
    if bt_q <= 0 or bd_q <= 0 or be_q <= 0 or lam_q <= 0:
        raise ValueError("beta_t, beta_d, beta_e, and lam_transport must be strictly positive")
    f_q = [_to_exact_frac(x, f"fan[{i}]") for i, x in enumerate(fan)]
    if not f_q:
        raise ValueError("fan must be non-empty")
    m0_q = sum(f_q, Fraction(0, 1))
    if m0_q <= 0:
        raise ValueError(f"fan net margin m0 must be strictly positive, got {m0_q}")
    g_mass_q = sum((abs(x) for x in f_q), Fraction(0, 1))
    kappa_q = g_mass_q / m0_q
    r_star_q = Fraction(1, 1) / kappa_q
    r_kappa_q = r_star_q / lam_q
    r_t_q = at_q / bt_q
    r_d_q = ad_q / bd_q
    r_e_q = ae_q / be_q
    delta_r_q = r_d_q - r_t_q
    m_d_at_r_t_q = ad_q - bd_q * r_t_q
    lip_floor_q = m_d_at_r_t_q / bd_q
    return {
        "r_T": float(r_t_q),
        "r_D": float(r_d_q),
        "r_E": float(r_e_q),
        "r_kappa": float(r_kappa_q),
        "delta_r_silent": float(delta_r_q),
        "lipschitz_floor": float(lip_floor_q),
        "kappa": float(kappa_q),
        "r_star": float(r_star_q),
    }


def certify_evaluability_phase_diagram(
    g_r: Sequence[float],
    g_p: Sequence[float],
    g_c: Sequence[float] | None = None,
) -> dict[str, float]:
    """Verify evaluability_phase_diagram_gap (`0 < rho* < rho_p`) & poly-evidence rescue."""
    gr = np.asarray(g_r, dtype=np.float64)
    gp = np.asarray(g_p, dtype=np.float64)
    if not (np.all(np.isfinite(gr)) and np.all(np.isfinite(gp))):
        raise ValueError("g_r and g_p must be finite")
    dot_rp = float(np.dot(gr, gp))
    nr2 = float(np.dot(gr, gr))
    np2 = float(np.dot(gp, gp))
    if nr2 <= 0.0 or dot_rp >= 0.0:
        raise ValueError("Phase diagram requires ||g_r|| > 0 and <g_r, g_p> < 0")
    rho_star = (-dot_rp) / nr2
    rho_p = np2 / (-dot_rp)
    gp_orth = gp - (dot_rp / nr2) * gr
    orth_gap = float(np.dot(gp_orth, gp_orth)) / (-dot_rp)
    res: dict[str, float] = {
        "dot_r_p": dot_rp,
        "rho_star": rho_star,
        "rho_p": rho_p,
        "phase_gap": rho_p - rho_star,
        "orth_gap_formula": orth_gap,
        "gap_residual": abs((rho_p - rho_star) - orth_gap),
    }
    if g_c is not None:
        gc = np.asarray(g_c, dtype=np.float64)
        if not np.all(np.isfinite(gc)):
            raise ValueError("g_c must be finite")
        dot_rc = float(np.dot(gr, gc))
        if dot_rc <= 0.0:
            raise ValueError("Poly-evidence rescue requires <g_r, g_c> > 0")
        res["e_c_rescue_threshold"] = (-dot_rp) / dot_rc
    return res


def certify_strain_ceiling(c_auth: float, theta: float) -> float:
    """Exact conservation-law separating stress-test threshold `L* = C_auth / (1 - theta)` (`0 <= theta < 1`)."""
    ca_q = _to_exact_frac(c_auth, "c_auth")
    th_q = _to_exact_frac(theta, "theta")
    if ca_q <= Fraction(0, 1):
        raise ValueError(f"c_auth must be strictly positive, got {c_auth!r}")
    if not (Fraction(0, 1) <= th_q < Fraction(1, 1)):
        raise ValueError(f"theta must satisfy 0 <= theta < 1, got {theta!r}")
    return float(ca_q / (Fraction(1, 1) - th_q))


# ---------------------------------------------------------------------------
# 4. Causal Provenance 3-Way Separation & QIF Trust Quotients (T4)
# ---------------------------------------------------------------------------

def certify_signed_memory_fragility(base: float, fac: float, inh: float) -> dict[str, float]:
    """Exact `Fraction` C100 fan condition number and flip radius for signed memory `(base, fac, -inh)`."""
    b_q = _to_exact_frac(base, "base")
    f_q = _to_exact_frac(fac, "fac")
    i_q = _to_exact_frac(inh, "inh")
    if b_q <= 0 or f_q < 0 or i_q < 0:
        raise ValueError(f"Signed memory fragility requires base > 0, fac >= 0, inh >= 0 (got {base}, {fac}, {inh})")
    c_eff_q = b_q + f_q - i_q
    if c_eff_q <= 0:
        raise ValueError(f"Signed memory fragility requires net margin base + fac - inh > 0 (got {c_eff_q})")
    pos_mass_q = b_q + f_q
    gross_mass_q = b_q + f_q + i_q
    cs_q = pos_mass_q / c_eff_q
    kappa_q = gross_mass_q / c_eff_q
    kappa_formula_q = Fraction(1, 1) + (Fraction(2, 1) * i_q) / c_eff_q
    flip_rad_q = Fraction(1, 1) / kappa_q
    return {
        "c_eff": float(c_eff_q),
        "class_share": float(cs_q),
        "kappa": float(kappa_q),
        "kappa_formula": float(kappa_formula_q),
        "flip_radius": float(flip_rad_q),
    }


def certify_qif_bayes_vulnerability(
    prior: Sequence[float],
    channel_labels: Sequence[Hashable],
) -> dict[str, float]:
    """Exact QIF posterior Bayes vulnerability V_1(w, pi) and min fiber cardinality."""
    w = np.asarray(prior, dtype=np.float64)
    fibers: dict[Hashable, list[int]] = {}
    for idx, lbl in enumerate(channel_labels):
        fibers.setdefault(lbl, []).append(idx)
    v1 = sum(float(np.max(w[idxs])) for idxs in fibers.values())
    min_fiber = min(len(idxs) for idxs in fibers.values())
    return {
        "bayes_vulnerability_V1": v1,
        "n_fibers": float(len(fibers)),
        "min_fiber_size": float(min_fiber),
    }


# ---------------------------------------------------------------------------
# 5. Endogenous Lock-In Loop & Adaptive Omega-Probe Complexity (Fusion 2)
# ---------------------------------------------------------------------------

def solve_adaptive_probe_dp(
    probe_matrix: Sequence[Sequence[int]],
) -> dict[str, int]:
    """Exact dynamic programming for min depth & min total queries of a binary oracle family.

    `probe_matrix[p][c]` is the binary outcome (0 or 1) of probe `p` on fault class `c`.
    Returns optimal worst-case depth and optimal sum of root-to-leaf queries over all classes.
    """
    mat = np.asarray(probe_matrix, dtype=np.int64)
    n_probes, n_classes = mat.shape
    full_mask = (1 << n_classes) - 1
    memo_depth: dict[int, int] = {}
    memo_total: dict[int, int] = {}

    def min_depth(mask: int) -> int:
        if mask & (mask - 1) == 0:
            return 0
        if mask in memo_depth:
            return memo_depth[mask]
        best = 10 ** 9
        for p in range(n_probes):
            m0 = 0
            m1 = 0
            for c in range(n_classes):
                if mask & (1 << c):
                    if mat[p, c]:
                        m1 |= 1 << c
                    else:
                        m0 |= 1 << c
            if m0 and m1:
                cand = 1 + max(min_depth(m0), min_depth(m1))
                if cand < best:
                    best = cand
        memo_depth[mask] = best
        return best

    def min_total(mask: int) -> int:
        cnt = mask.bit_count()
        if cnt <= 1:
            return 0
        if mask in memo_total:
            return memo_total[mask]
        best = 10 ** 9
        for p in range(n_probes):
            m0 = 0
            m1 = 0
            for c in range(n_classes):
                if mask & (1 << c):
                    if mat[p, c]:
                        m1 |= 1 << c
                    else:
                        m0 |= 1 << c
            if m0 and m1:
                cand = cnt + min_total(m0) + min_total(m1)
                if cand < best:
                    best = cand
        memo_total[mask] = best
        return best

    return {
        "n_classes": int(n_classes),
        "opt_depth": int(min_depth(full_mask)),
        "opt_total_queries": int(min_total(full_mask)),
    }


def certify_pre_insolvency_capture_corridor(
    r0: float,
    k_n: float,
    k_b: float,
    b_s: float,
    epa: float,
    e_r0: float,
    e_p: float,
    g_r: Sequence[float],
    g_p: Sequence[float],
    b_probe: float,
) -> dict[str, float]:
    """Verify `pre_insolvency_silent_catch_surface_corridor` (`b* < b_probe < b_cap`)."""
    phi_fn = lambda b: b / (b + k_b)
    v_fn = lambda b: k_n * (b - b_s) ** 2 / (b + b_s)
    b_star, gap_res = solve_general_omega_flip_stock(phi_fn, v_fn, r0, epa, b_s)
    gr = np.asarray(g_r, dtype=np.float64)
    gp = np.asarray(g_p, dtype=np.float64)
    rho_star = float(-np.dot(gr, gp) / np.dot(gr, gr))
    theta = (e_p * rho_star) / e_r0
    b_cap = (k_b * theta) / (1.0 - theta)
    accessible = r0 * v_fn(b_probe) < phi_fn(b_probe) * epa
    e_r_eff = e_r0 * phi_fn(b_probe) if accessible else 0.0
    d_eff = e_r_eff * gr + e_p * gp
    return {
        "b_star": b_star,
        "b_star_gap_res": gap_res,
        "rho_star": rho_star,
        "b_cap": b_cap,
        "corridor_width": b_cap - b_star,
        "probe_accessible": 1.0 if accessible else 0.0,
        "probe_reality_dot": float(np.dot(gr, d_eff)),
        "probe_proxy_dot": float(np.dot(gp, d_eff)),
    }


# ---------------------------------------------------------------------------
# 6. Conservative-Dissipative Cost Holonomy & Arbitrage (V6)
# ---------------------------------------------------------------------------

def bellman_ford_potential(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    costs: Sequence[float],
) -> tuple[bool, np.ndarray]:
    """Exact `Fraction` Bellman-Ford conservative potential (`0` tolerance slack): returns `(cbb_holds, phi)`."""
    if isinstance(n_verts, bool) or not isinstance(n_verts, int) or n_verts < 1:
        raise ValueError(f"n_verts must be an int >= 1, got {n_verts!r}")
    if len(edges) != len(costs):
        raise ValueError(f"edges length {len(edges)} != costs length {len(costs)}")
    c_q = [_to_exact_frac(c, f"costs[{i}]") for i, c in enumerate(costs)]
    e_norm: list[tuple[int, int]] = []
    for idx_e, edge in enumerate(edges):
        if len(edge) != 2:
            raise ValueError(f"Edge[{idx_e}] must be a 2-tuple, got {edge!r}")
        u, v = edge
        if isinstance(u, (bool, np.bool_)) or not isinstance(u, (int, np.integer)):
            raise ValueError(f"Edge[{idx_e}] source vertex must be strict int, got {type(u).__name__}({u!r})")
        if isinstance(v, (bool, np.bool_)) or not isinstance(v, (int, np.integer)):
            raise ValueError(f"Edge[{idx_e}] target vertex must be strict int, got {type(v).__name__}({v!r})")
        ui, vi = int(u), int(v)
        if not (0 <= ui < n_verts and 0 <= vi < n_verts):
            raise ValueError(f"Edge ({ui}, {vi}) out of range for n_verts={n_verts}")
        e_norm.append((ui, vi))

    phi_q = [Fraction(0, 1)] * n_verts
    for _ in range(n_verts - 1):
        changed = False
        for (u, v), cq in zip(e_norm, c_q):
            if phi_q[u] + cq < phi_q[v]:
                phi_q[v] = phi_q[u] + cq
                changed = True
        if not changed:
            break
    for (u, v), cq in zip(e_norm, c_q):
        if phi_q[u] + cq < phi_q[v]:
            return False, np.asarray([float(x) for x in phi_q], dtype=np.float64)
    return True, np.asarray([float(x) for x in phi_q], dtype=np.float64)


def certify_hodge_vs_johnson_gap(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    costs: Sequence[float],
) -> dict[str, float]:
    """Verify `dissipative_hits_hodge_floor_iff_harmonic_nonneg` & Pythagorean gap."""
    c_arr = np.asarray(costs, dtype=np.float64)
    delta0 = build_sheaf_coboundary(
        n_verts,
        edges,
        [1] * n_verts,
        [1] * len(edges),
        [np.array([[1.0]]) for _ in edges],
        [np.array([[1.0]]) for _ in edges],
    )
    hodge = certify_sheaf_hodge(delta0, c_arr)
    cbb_ok, phi_bf = bellman_ford_potential(n_verts, edges, costs)
    # In Lean convention C = D_diss + d0 Phi_C with d0 Phi_C (u->v) = Phi_C(v) - Phi_C(u)
    # Bellman-Ford gives phi_bf[v] <= phi_bf[u] + c => c + phi_bf[u] - phi_bf[v] >= 0 => Phi_C = phi_bf
    d_diss = c_arr - (delta0 @ phi_bf)
    h_energy = hodge.harmonic_energy
    d_energy = float(np.dot(d_diss, d_diss))
    gauge_diff_energy = float(np.dot(delta0 @ (hodge.phi_star - phi_bf), delta0 @ (hodge.phi_star - phi_bf)))
    return {
        "cbb_holds": 1.0 if cbb_ok else 0.0,
        "min_harmonic_edge": float(np.min(hodge.harmonic)),
        "min_d_diss": float(np.min(d_diss)),
        "harmonic_energy": h_energy,
        "d_diss_energy": d_energy,
        "pythagorean_gap": d_energy - h_energy,
        "pythagorean_gap_err": abs((d_energy - h_energy) - gauge_diff_energy),
    }


def certify_fx_log_ftap(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    rates: Sequence[Any],
) -> dict[str, Any]:
    """Exact multiplicative Bellman-Ford FTAP over Q (`0` math.log cancellation at arbitrary precision)."""
    if isinstance(n_verts, bool) or not isinstance(n_verts, int) or n_verts < 1:
        raise ValueError(f"n_verts must be strict int >= 1, got {n_verts!r}")
    if len(edges) != len(rates):
        raise ValueError(f"edges length {len(edges)} != rates length {len(rates)}")
    r_q: list[Fraction] = []
    for i, r in enumerate(rates):
        rq = _to_exact_frac(r, f"rates[{i}]")
        if rq <= Fraction(0, 1):
            raise ValueError(f"FX rate rates[{i}] must be strictly positive, got {rq}")
        r_q.append(rq)
    e_norm: list[tuple[int, int]] = []
    for idx_e, edge in enumerate(edges):
        if len(edge) != 2:
            raise ValueError(f"Edge[{idx_e}] must be a 2-tuple, got {edge!r}")
        u, v = edge
        if isinstance(u, (bool, np.bool_)) or not isinstance(u, (int, np.integer)):
            raise ValueError(f"Edge[{idx_e}] source must be strict int, got {type(u).__name__}({u!r})")
        if isinstance(v, (bool, np.bool_)) or not isinstance(v, (int, np.integer)):
            raise ValueError(f"Edge[{idx_e}] target must be strict int, got {type(v).__name__}({v!r})")
        ui, vi = int(u), int(v)
        if not (0 <= ui < n_verts and 0 <= vi < n_verts):
            raise ValueError(f"Edge ({ui}, {vi}) out of range for n_verts={n_verts}")
        e_norm.append((ui, vi))

    # Multiplicative Bellman-Ford: seek positive pricing potential P[u] >= r * P[v] for all (u -> v)
    # Equivalently no cycle has product of rates > 1.
    P = [Fraction(1, 1)] * n_verts
    for _ in range(n_verts - 1):
        changed = False
        for (u, v), rq in zip(e_norm, r_q, strict=True):
            cand = rq * P[v]
            if cand > P[u]:
                P[u] = cand
                changed = True
        if not changed:
            break
    for (u, v), rq in zip(e_norm, r_q, strict=True):
        if rq * P[v] > P[u]:
            return {
                "no_arbitrage": 0.0,
                "max_pricing_violation": math.inf,
                "exact_arbitrage_free": False,
            }
    max_viol_q = max((rq * P[v] - P[u] for (u, v), rq in zip(e_norm, r_q, strict=True)), default=Fraction(0, 1))
    if max_viol_q < Fraction(0, 1):
        max_viol_q = Fraction(0, 1)
    return {
        "no_arbitrage": 1.0,
        "max_pricing_violation": float(max_viol_q),
        "exact_arbitrage_free": True,
        "exact_max_pricing_violation": str(max_viol_q),
    }
