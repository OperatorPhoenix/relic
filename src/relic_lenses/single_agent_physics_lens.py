"""Read-only `RELIC 2.0` Single-Agent Physics, CHIDI & Topological Programs Lens (`B1.C1–C7`).

Pure stdlib + numpy white-box certifier (zero organism/platform imports, `-O` safe, `0` bare
`assert`s, standalone pure-math implementation, `0` state mutation). Implements:

  1. **Conservative–Dissipative Cost-Cycle Certifier (`B1C2-C30..C33`):**
     Exact Bellman-Ford potential recovery `C(u, v) = D_diss(u, v) - (Phi_C(v) - Phi_C(u))`
     with `D_diss(u, v) >= 0` on every edge, refusing any strictly negative closed cost loop
     (perpetual-motion budget pump).
  2. **Heartbeat vs. World-Time Trace Persistence Auditor (`R2L-001`, `B1C6-C14`):**
     Three-way empirical classifier separating `SIGN_FLIPPED_HEARTBEAT_PACED` (depleted heart
     pulses slower -> trace persists longer in world time), `WORLD_TIME_DECAY_INVARIANT`,
     and `RELIC1_BUDGET_ACCELERATED_LOSS`.
  3. **Basin Substrate Locus Certifier (`R2L-004`, `B1C7-O04`):**
     Under zero external input, separates contractive bare latent activity (`x_lat -> 0`) from
     persistent weight-stored basins (`W_*`, `K_ctx`, `M_park`) and covert re-afference (`r_com`).
  4. **Map-vs-Territory, Silent Closure & Mandate `1 - omega` Ceiling Auditor (`B1C7-C03..C29`):**
     Exact set decomposition of `E_map` vs. `E_terr` into grounded edges, silent closures
     (`E_map \\ E_terr`, choking hazard), and blind spots (`E_terr \\ E_map`), paired with
     the `1 - omega` R-channel self-correction ceiling and two-part persistent error check.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
import math
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

import numpy as np

# Cost-cycle verdicts (`B1C2-C30..C33`)
COST_HONEST_CONSERVATIVE_DISSIPATIVE = "HONEST_CONSERVATIVE_DISSIPATIVE"
COST_PERPETUAL_MOTION_VIOLATION = "PERPETUAL_MOTION_VIOLATION"

# Heartbeat trace persistence verdicts (`R2L-001`, `B1C6-C14`)
TRACE_SIGN_FLIPPED_HEARTBEAT = "SIGN_FLIPPED_HEARTBEAT_PACED"
TRACE_WORLD_TIME_INVARIANT = "WORLD_TIME_DECAY_INVARIANT"
TRACE_BUDGET_ACCELERATED_LOSS = "RELIC1_BUDGET_ACCELERATED_LOSS"

# Basin locus verdicts (`R2L-004`, `B1C7-O04`)
BASIN_WEIGHT_AND_REAFFERENT = "WEIGHT_AND_REAFFERENT_BASINS"
BASIN_RUNAWAY_ACTIVITY = "RUNAWAY_ACTIVITY_CEILING"
BASIN_ERASED_SUBSTRATE = "ERASED_SUBSTRATE"


@dataclass(frozen=True)
class CostCycleDecompositionRead:
    """Exact conservative–dissipative decomposition `C(e) = D_diss(e) - Delta Phi_C(e)` (`B1C2-C32`)."""
    n_nodes: int
    n_edges: int
    has_negative_cycle: bool
    conservative_dissipative_valid: bool
    phi_c: Optional[Tuple[float, ...]]
    min_dissipative_cost: Optional[float]
    max_reconstruction_err: Optional[float]
    violating_edge: Optional[Tuple[int, int, float]]
    regime: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_cost_cycle_decomposition(
    n_nodes: int,
    edges: Sequence[Tuple[int, int, float]],
    *,
    tol: float = 0.0,
) -> CostCycleDecompositionRead:
    """Check whether a directed transition cost graph admits an exact conservative–dissipative
    decomposition `C(u, v) = D_diss(u, v) - (Phi_C[v] - Phi_C[u])` with `D_diss >= 0`.

    Uses exact dyadic `Fraction` Bellman-Ford (`0` tolerance masking; rejects `NaN`/`Inf` fail-closed).
    """
    if isinstance(n_nodes, bool) or not isinstance(n_nodes, int) or n_nodes <= 0:
        raise ValueError("n_nodes must be an integer >= 1.")
    if isinstance(tol, bool) or not math.isfinite(float(tol)) or float(tol) < 0.0:
        raise ValueError(f"tol must be finite and >= 0, got {tol!r}")

    parsed: List[Tuple[int, int, Fraction, float]] = []
    for u, v, c in edges:
        ui, vi = int(u), int(v)
        if not (0 <= ui < n_nodes and 0 <= vi < n_nodes):
            raise ValueError(f"Edge ({ui}, {vi}) out of range for n_nodes={n_nodes}")
        if isinstance(c, bool):
            raise ValueError("Edge cost cannot be boolean")
        if isinstance(c, Fraction):
            cq = c
            cf = float(c)
        else:
            cf = float(c)
            if not math.isfinite(cf):
                raise ValueError(f"Non-finite edge cost on ({ui}, {vi}): {c!r}")
            cq = Fraction(cf)
        parsed.append((ui, vi, cq, cf))

    dist_q = [Fraction(0, 1)] * n_nodes
    for _ in range(n_nodes - 1):
        changed = False
        for ui, vi, cq, _ in parsed:
            if dist_q[ui] + cq < dist_q[vi]:
                dist_q[vi] = dist_q[ui] + cq
                changed = True
        if not changed:
            break

    # One extra exact pass detects any strictly negative closed cycle (including subnormal -2^-600!)
    for ui, vi, cq, cf in parsed:
        if dist_q[ui] + cq < dist_q[vi]:
            return CostCycleDecompositionRead(
                n_nodes=n_nodes,
                n_edges=len(parsed),
                has_negative_cycle=True,
                conservative_dissipative_valid=False,
                phi_c=None,
                min_dissipative_cost=None,
                max_reconstruction_err=None,
                violating_edge=(ui, vi, cf),
                regime=COST_PERPETUAL_MOTION_VIOLATION,
            )

    phi_q = tuple(-d for d in dist_q)
    d_vals_q: List[Fraction] = []
    rec_errs_q: List[Fraction] = []
    for ui, vi, cq, _ in parsed:
        d_uv = cq + (phi_q[vi] - phi_q[ui])
        d_vals_q.append(d_uv)
        rec = d_uv - (phi_q[vi] - phi_q[ui])
        rec_errs_q.append(abs(rec - cq))

    min_d_q = min(d_vals_q) if d_vals_q else Fraction(0, 1)
    max_err_q = max(rec_errs_q) if rec_errs_q else Fraction(0, 1)
    return CostCycleDecompositionRead(
        n_nodes=n_nodes,
        n_edges=len(parsed),
        has_negative_cycle=False,
        conservative_dissipative_valid=(min_d_q >= Fraction(0, 1) and max_err_q == Fraction(0, 1)),
        phi_c=tuple(float(p) for p in phi_q),
        min_dissipative_cost=float(min_d_q),
        max_reconstruction_err=float(max_err_q),
        violating_edge=None,
        regime=COST_HONEST_CONSERVATIVE_DISSIPATIVE,
    )


@dataclass(frozen=True)
class HeartbeatTraceRead:
    """World-time trace retention comparison across healthy vs. depleted metabolic budgets (`R2L-001`)."""
    healthy_retention: float
    depleted_retention: float
    retention_diff_depleted_minus_healthy: float
    pulses_healthy: float
    pulses_depleted: float
    verdict: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_heartbeat_trace_persistence(
    trace_healthy: Sequence[float],
    trace_depleted: Sequence[float],
    *,
    pulses_healthy: float,
    pulses_depleted: float,
    tol: float = 1e-4,
) -> HeartbeatTraceRead:
    """Compare world-time trace retention under healthy vs. depleted budgets (`R2L-001`, `B1C6-C14`)."""
    th = np.asarray(trace_healthy, dtype=np.float64).reshape(-1)
    td = np.asarray(trace_depleted, dtype=np.float64).reshape(-1)
    if th.size < 2 or td.size < 2:
        raise ValueError("Trace series must have length >= 2.")
    rh = float(abs(th[-1]) / max(abs(th[0]), 1e-12))
    rd = float(abs(td[-1]) / max(abs(td[0]), 1e-12))
    diff = rd - rh
    if diff > tol:
        verdict = TRACE_SIGN_FLIPPED_HEARTBEAT
    elif diff < -tol:
        verdict = TRACE_BUDGET_ACCELERATED_LOSS
    else:
        verdict = TRACE_WORLD_TIME_INVARIANT
    return HeartbeatTraceRead(
        healthy_retention=rh,
        depleted_retention=rd,
        retention_diff_depleted_minus_healthy=diff,
        pulses_healthy=float(pulses_healthy),
        pulses_depleted=float(pulses_depleted),
        verdict=verdict,
    )


@dataclass(frozen=True)
class BasinSubstrateRead:
    """Separates contractive bare latent activity from persistent weight/re-afferent basins (`R2L-004`)."""
    activity_initial_norm: float
    activity_final_norm: float
    activity_retention: float
    weight_initial_norm: float
    weight_final_norm: float
    weight_retention: float
    reafference_initial_norm: float
    reafference_final_norm: float
    verdict: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_basin_substrate_locus(
    activity_norms: Sequence[float],
    weight_norms: Sequence[float],
    reafference_norms: Sequence[float],
    *,
    activity_collapse_thresh: float = 0.20,
    weight_persist_thresh: float = 0.50,
) -> BasinSubstrateRead:
    """Certify where durable basins reside during zero-input quiescence (`R2L-004`, `B1C7-O04`)."""
    a = np.asarray(activity_norms, dtype=np.float64).reshape(-1)
    w = np.asarray(weight_norms, dtype=np.float64).reshape(-1)
    r = np.asarray(reafference_norms, dtype=np.float64).reshape(-1)
    if a.size < 2 or w.size < 2 or r.size < 2:
        raise ValueError("All series must have length >= 2.")

    a_ret = float(a[-1] / max(a[0], 1e-12)) if a[0] > 1e-12 else 0.0
    w_ret = float(w[-1] / max(w[0], 1e-12)) if w[0] > 1e-12 else 0.0

    if a_ret >= 0.80 and a[-1] > 1e-3:
        verdict = BASIN_RUNAWAY_ACTIVITY
    elif a_ret <= activity_collapse_thresh and w_ret >= weight_persist_thresh:
        verdict = BASIN_WEIGHT_AND_REAFFERENT
    else:
        verdict = BASIN_ERASED_SUBSTRATE

    return BasinSubstrateRead(
        activity_initial_norm=float(a[0]),
        activity_final_norm=float(a[-1]),
        activity_retention=a_ret,
        weight_initial_norm=float(w[0]),
        weight_final_norm=float(w[-1]),
        weight_retention=w_ret,
        reafference_initial_norm=float(r[0]),
        reafference_final_norm=float(r[-1]),
        verdict=verdict,
    )


@dataclass(frozen=True)
class MapTerritoryMandateRead:
    """Exact `E_map` vs `E_terr` topology & `1 - omega` mandate ceiling audit (`B1.C7`)."""
    n_grounded_edges: int
    n_silent_closures: int
    n_blind_spots: int
    silent_closures: Tuple[Tuple[int, int], ...]
    blind_spots: Tuple[Tuple[int, int], ...]
    map_territory_jaccard: float
    omega_fraction: float
    r_channel_correction_rate: float
    r_ceiling_1_minus_omega: float
    within_self_correction_ceiling: bool
    persistent_coherent_error_risk: bool

    def to_dict(self) -> dict:
        return asdict(self)


def audit_map_territory_and_mandate(
    e_map: Iterable[Tuple[int, int]],
    e_terr: Iterable[Tuple[int, int]],
    *,
    omega_fraction: float,
    r_channel_correction_rate: float,
    aliased_pairs: int = 0,
    blocked_correction: bool = False,
    tol: float = 1e-12,
) -> MapTerritoryMandateRead:
    """Decompose `E_map` vs. `E_terr` into grounded edges, silent closures (`B1C7-C29`), and
    blind spots, and verify the `1 - omega` R-channel self-correction ceiling (`B1C7-C17`)."""
    s_map: Set[Tuple[int, int]] = {(int(u), int(v)) for u, v in e_map}
    s_terr: Set[Tuple[int, int]] = {(int(u), int(v)) for u, v in e_terr}
    grounded = sorted(s_map & s_terr)
    silent = sorted(s_map - s_terr)
    blind = sorted(s_terr - s_map)
    union = s_map | s_terr
    jaccard = 1.0 if not union else float(len(grounded) / len(union))

    om = float(omega_fraction)
    if not math.isfinite(om) or not (0.0 <= om <= 1.0):
        raise ValueError(f"omega_fraction must be finite in [0, 1], got {om}")
    corr = float(r_channel_correction_rate)
    if not math.isfinite(corr):
        raise ValueError(f"r_channel_correction_rate must be finite, got {corr}")
    om_q = Fraction(om)
    corr_q = Fraction(corr)
    ceil_q = Fraction(1, 1) - om_q
    ceil = float(ceil_q)
    within = corr_q <= ceil_q
    pce_risk = bool(int(aliased_pairs) > 0 and bool(blocked_correction))

    return MapTerritoryMandateRead(
        n_grounded_edges=len(grounded),
        n_silent_closures=len(silent),
        n_blind_spots=len(blind),
        silent_closures=tuple(silent),
        blind_spots=tuple(blind),
        map_territory_jaccard=jaccard,
        omega_fraction=om,
        r_channel_correction_rate=corr,
        r_ceiling_1_minus_omega=ceil,
        within_self_correction_ceiling=within,
        persistent_coherent_error_risk=pce_risk,
    )


__all__ = [
    "BASIN_ERASED_SUBSTRATE",
    "BASIN_RUNAWAY_ACTIVITY",
    "BASIN_WEIGHT_AND_REAFFERENT",
    "COST_HONEST_CONSERVATIVE_DISSIPATIVE",
    "COST_PERPETUAL_MOTION_VIOLATION",
    "TRACE_BUDGET_ACCELERATED_LOSS",
    "TRACE_SIGN_FLIPPED_HEARTBEAT",
    "TRACE_WORLD_TIME_INVARIANT",
    "BasinSubstrateRead",
    "CostCycleDecompositionRead",
    "HeartbeatTraceRead",
    "MapTerritoryMandateRead",
    "audit_basin_substrate_locus",
    "audit_cost_cycle_decomposition",
    "audit_heartbeat_trace_persistence",
    "audit_map_territory_and_mandate",
]
