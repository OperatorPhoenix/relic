"""Read-only white-box Federation & Institutional Epistemics drawer (`Federation-Lens`, RELIC 2.0).

Pure stdlib + numpy, DLL-free, `-O`-safe (zero bare `assert` statements), zero
organism/platform imports (standalone pure-math implementation). Thin caller over both
`relic_lenses.relic_lens` (`RC-Lens`) and
`relic_lenses.relic_cross_field_cert` (`FederationSheafEpistemics.lean`).

Implements five exact Federation (`B1.C9`, `B3.C6-C9`, `B4.C19`) white-box audits:
  1. `audit_belief_sheaf`: cellular sheaf coboundary `delta_0`, exact Hodge decomposition
     (`dim H^0`, `dim H^1`, `exact_energy`, `harmonic_energy`), internal `FD1` coherence
     strictly separated from external `V_F` ground-truth correspondence, shared blind-spot
     detection (`B1C9-C10`), and exact regime verdict (`GROUNDED_COHERENT_FEDERATION`,
     `COLLECTIVE_HALLUCINATION`, `FACTION_CAPTURED_OR_INCOHERENT`, `SHARED_BLIND_SPOT_WALL`).
  2. `audit_third_chart_rescue`: compares every dyad (`N = 2`) against the full `N >= 3`
     Federation to certify when a 3rd independent chart breaks a shared dyadic blind spot
     (`B1C9-C27`) vs. when a redundant chart adds `0` coverage.
  3. `audit_conditioned_collective_transition`: exact counterfactual Möbius/Harsanyi order-2
     interaction bar (`Delta_int = Y_11 - Y_10 - Y_01 + Y_00`) separating genuine multi-member
     conditioned `delta_F` from unilateral or additive common-cause aggregation (`B1C9-C07..C08`).
  4. `audit_governance_from_members`: maps per-member `RC-Lens` states (`Ω_e` depletion ->
     `unheardSilence`, unencoded referent -> `vacancy`, `net_valence`/`slot_dread` ->
     `endorse`/`dissent`/`abstention`) straight into `canonical_governance_rule` (`B4.C19`).
  5. `audit_workbench_federation`: zero-mutation end-to-end bridge over `N >= 2` plain organism
     state dicts (`workbench.py` snapshots), projecting all members across a shared query roster.
"""
from __future__ import annotations

import itertools
from dataclasses import asdict, dataclass
from typing import Any, Mapping, Optional, Sequence, Tuple

import numpy as np

from .relic_cross_field_cert import (
        SIGNAL_ABSTENTION,
        SIGNAL_DISSENT,
        SIGNAL_ENDORSE,
        SIGNAL_UNHEARD_SILENCE,
        SIGNAL_VACANCY,
        build_sheaf_coboundary,
        canonical_governance_rule,
        certify_cutset_suppression,
        certify_sheaf_hodge,
    )
from .relic_lens import (
        kin_indiv_signature,
        project_directed_channel,
        state_digest_sha256,
    )

# ---------------------------------------------------------------------------
# Regime Constants
# ---------------------------------------------------------------------------

FED_REGIME_GROUNDED_COHERENT = "GROUNDED_COHERENT_FEDERATION"
FED_REGIME_COLLECTIVE_HALLUCINATION = "COLLECTIVE_HALLUCINATION"
FED_REGIME_INCOHERENT_OR_CAPTURED = "FACTION_CAPTURED_OR_INCOHERENT"
FED_REGIME_SHARED_BLIND_SPOT = "SHARED_BLIND_SPOT_WALL"
FED_REGIME_UNGROUNDED_COHERENT = "INTERNAL_FD1_COHERENT_NO_GT"

TRANS_GENUINE_CONDITIONED = "GENUINE_CONDITIONED_FEDERATION"
TRANS_ADDITIVE_ONLY = "ADDITIVE_AGGREGATION_ONLY"
TRANS_UNILATERAL_OR_COMMON_CAUSE = "UNILATERAL_OR_COMMON_CAUSE"


# ---------------------------------------------------------------------------
# 1. Cellular Sheaf Belief Gluing: FD1 Coherence vs. External V_F Truth
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FederationSheafRead:
    n_members: int
    n_queries: int
    n_edges: int
    dim_h0: int
    dim_h1: int
    exact_energy: float
    harmonic_energy: float
    pythagorean_err: float
    adjoint_residual: float
    fd1_edge_disagreement_l2: float
    is_fd1_coherent: bool
    shared_blind_spot_indices: Tuple[int, ...]
    v_f_pooled_error_l2: Optional[float]
    v_f_mean_member_error_l2: Optional[float]
    v_f_best_member_error_l2: Optional[float]
    epistemic_regime: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_belief_sheaf(
    member_ids: Sequence[str],
    belief_vectors: Sequence[Sequence[float] | np.ndarray],
    *,
    ground_truth: Optional[Sequence[float] | np.ndarray] = None,
    edges: Optional[Sequence[Tuple[int, int]]] = None,
    visibility_masks: Optional[Sequence[Sequence[int] | Sequence[bool] | np.ndarray]] = None,
    edge_cochains: Optional[Sequence[Sequence[float] | np.ndarray]] = None,
    coherence_tol: float = 1e-3,
    truth_tol: float = 1e-2,
) -> FederationSheafRead:
    """Run exact cellular-sheaf Hodge decomposition (`FederationSheafEpistemics.lean`) over
    `N` members' local belief vectors, strictly separating internal `FD1` consistency from
    external `V_F` reality correspondence (`B1C9-C09`, `B1C9-C25..C26`).

    When `visibility_masks` are provided (`[N, Q]` binary), each edge `(u, v)` couples only
    the query coordinates mutually visible to `u` and `v`, and any query coordinate invisible
    to ALL `N` members is flagged in `shared_blind_spot_indices` (`B1C9-C10`).
    When `edge_cochains` are supplied directly (e.g., to test non-exact cyclic transport /
    `dim H^1 > 0` obstructions), they are passed directly as the 1-cochain `omega`.
    """
    n_mem = len(member_ids)
    if n_mem < 2:
        raise ValueError(f"Federation audit requires at least 2 members; got {n_mem}")
    if len(belief_vectors) != n_mem:
        raise ValueError("member_ids and belief_vectors length mismatch")

    b_mat = np.asarray([np.asarray(v, dtype=np.float64) for v in belief_vectors], dtype=np.float64)
    if b_mat.ndim != 2 or b_mat.shape[1] < 1:
        raise ValueError(f"belief_vectors must form a non-empty 2D [N, Q] array; got {b_mat.shape}")
    n_q = int(b_mat.shape[1])

    if visibility_masks is None:
        masks = np.ones((n_mem, n_q), dtype=bool)
    else:
        masks = np.asarray(visibility_masks, dtype=bool)
        if masks.shape != (n_mem, n_q):
            raise ValueError(f"visibility_masks shape {masks.shape} != {(n_mem, n_q)}")

    blind_idx = tuple(int(q) for q in range(n_q) if not np.any(masks[:, q]))

    raw_edges = (
        [(i, j) for i in range(n_mem) for j in range(i + 1, n_mem)]
        if edges is None
        else [(int(u), int(v)) for u, v in edges]
    )

    v_dims = [int(np.sum(masks[i])) for i in range(n_mem)]
    active_cols = [np.flatnonzero(masks[i]) for i in range(n_mem)]

    # Build exact restriction matrices on every edge with non-empty mutual overlap
    valid_edges = []
    e_dims = []
    res_src = []
    res_tgt = []
    omega_parts = []

    for e_idx, (u, v) in enumerate(raw_edges):
        shared_q = np.flatnonzero(masks[u] & masks[v])
        if shared_q.size == 0:
            continue
        valid_edges.append((u, v))
        e_dims.append(int(shared_q.size))
        ru = np.zeros((shared_q.size, v_dims[u]), dtype=np.float64)
        rv = np.zeros((shared_q.size, v_dims[v]), dtype=np.float64)
        for row_k, q_coord in enumerate(shared_q):
            col_u = int(np.searchsorted(active_cols[u], q_coord))
            col_v = int(np.searchsorted(active_cols[v], q_coord))
            ru[row_k, col_u] = 1.0
            rv[row_k, col_v] = 1.0
        res_src.append(ru)
        res_tgt.append(rv)
        if edge_cochains is not None:
            omega_parts.append(np.asarray(edge_cochains[e_idx], dtype=np.float64).reshape(-1))
        else:
            omega_parts.append(b_mat[v, shared_q] - b_mat[u, shared_q])

    if valid_edges:
        d0 = build_sheaf_coboundary(n_mem, valid_edges, v_dims, e_dims, res_src, res_tgt)
        omega = np.concatenate(omega_parts, axis=0)
        hodge = certify_sheaf_hodge(d0, omega)
        dim_h0 = hodge.dim_h0
        dim_h1 = hodge.dim_h1
        exact_e = hodge.exact_energy
        harm_e = hodge.harmonic_energy
        pyth_err = hodge.pythagorean_err
        adj_res = hodge.adjoint_residual
        fd1_l2 = float(np.linalg.norm(omega))
    else:
        dim_h0 = int(sum(v_dims))
        dim_h1 = 0
        exact_e = 0.0
        harm_e = 0.0
        pyth_err = 0.0
        adj_res = 0.0
        fd1_l2 = 0.0

    is_fd1 = (fd1_l2 <= coherence_tol) and (harm_e <= coherence_tol * coherence_tol)

    # External V_F correspondence against ground_truth (strictly separate from FD1!)
    vf_pooled: Optional[float] = None
    vf_mean: Optional[float] = None
    vf_best: Optional[float] = None
    if ground_truth is not None:
        gt = np.asarray(ground_truth, dtype=np.float64).reshape(-1)
        if gt.shape[0] != n_q:
            raise ValueError(f"ground_truth length {gt.shape[0]} != n_queries {n_q}")
        # Routed collective estimate over visible coordinates (0 where universally blind)
        pooled = np.zeros(n_q, dtype=np.float64)
        for q in range(n_q):
            vis_m = np.flatnonzero(masks[:, q])
            if vis_m.size > 0:
                pooled[q] = float(np.mean(b_mat[vis_m, q]))
        vf_pooled = float(np.linalg.norm(pooled - gt))
        mem_errs = []
        for i in range(n_mem):
            est_i = np.where(masks[i], b_mat[i], 0.0)
            mem_errs.append(float(np.linalg.norm(est_i - gt)))
        vf_mean = float(np.mean(mem_errs))
        vf_best = float(np.min(mem_errs))

    # Classify collective epistemic regime
    if not is_fd1:
        regime = FED_REGIME_INCOHERENT_OR_CAPTURED
    elif blind_idx:
        regime = FED_REGIME_SHARED_BLIND_SPOT
    elif vf_pooled is None:
        regime = FED_REGIME_UNGROUNDED_COHERENT
    elif vf_pooled <= truth_tol:
        regime = FED_REGIME_GROUNDED_COHERENT
    else:
        regime = FED_REGIME_COLLECTIVE_HALLUCINATION

    return FederationSheafRead(
        n_members=n_mem,
        n_queries=n_q,
        n_edges=len(valid_edges),
        dim_h0=dim_h0,
        dim_h1=dim_h1,
        exact_energy=exact_e,
        harmonic_energy=harm_e,
        pythagorean_err=pyth_err,
        adjoint_residual=adj_res,
        fd1_edge_disagreement_l2=fd1_l2,
        is_fd1_coherent=is_fd1,
        shared_blind_spot_indices=blind_idx,
        v_f_pooled_error_l2=vf_pooled,
        v_f_mean_member_error_l2=vf_mean,
        v_f_best_member_error_l2=vf_best,
        epistemic_regime=regime,
    )


# ---------------------------------------------------------------------------
# 2. Third-Chart Diversity Rescue Audit (B1C9-C27, B1C9-D03)
# ---------------------------------------------------------------------------

def audit_third_chart_rescue(
    member_ids: Sequence[str],
    belief_vectors: Sequence[Sequence[float] | np.ndarray],
    visibility_masks: Sequence[Sequence[int] | Sequence[bool] | np.ndarray],
    ground_truth: Sequence[float] | np.ndarray,
) -> dict:
    """Compare every dyad (`N = 2`) against the full `N >= 3` Federation to quantify
    whether adding an independent 3rd chart eliminates shared dyadic blind spots and
    lowers pooled `V_F` error (`B1C9-C27`, `B1C9-D03`).
    """
    full = audit_belief_sheaf(
        member_ids, belief_vectors, ground_truth=ground_truth, visibility_masks=visibility_masks
    )
    dyad_rows = []
    for i, j in itertools.combinations(range(len(member_ids)), 2):
        sub = audit_belief_sheaf(
            [member_ids[i], member_ids[j]],
            [belief_vectors[i], belief_vectors[j]],
            ground_truth=ground_truth,
            visibility_masks=[visibility_masks[i], visibility_masks[j]],
        )
        dyad_rows.append({
            "pair": [member_ids[i], member_ids[j]],
            "blind_count": len(sub.shared_blind_spot_indices),
            "blind_indices": list(sub.shared_blind_spot_indices),
            "v_f_pooled_error_l2": sub.v_f_pooled_error_l2,
        })
    min_dyad_blind = min(r["blind_count"] for r in dyad_rows) if dyad_rows else 0
    max_dyad_blind = max(r["blind_count"] for r in dyad_rows) if dyad_rows else 0
    best_dyad_err = min(float(r["v_f_pooled_error_l2"]) for r in dyad_rows) if dyad_rows else 0.0
    full_blind = len(full.shared_blind_spot_indices)
    full_err = float(full.v_f_pooled_error_l2 or 0.0)
    return {
        "n_members": len(member_ids),
        "dyads": dyad_rows,
        "full_blind_count": full_blind,
        "full_v_f_error_l2": full_err,
        "min_dyad_blind_count": min_dyad_blind,
        "max_dyad_blind_count": max_dyad_blind,
        "blind_spots_closed_vs_worst_dyad": max_dyad_blind - full_blind,
        "strict_third_chart_coverage_rescue": full_blind < min_dyad_blind,
        "strict_third_chart_accuracy_rescue": full_err < best_dyad_err - 1e-9,
    }


# ---------------------------------------------------------------------------
# 3. Counterfactual Conditioned Collective Transition Bar (B1C9-C07..C08)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ConditionedTransitionRead:
    y_00: float
    y_10: float
    y_01: float
    y_11: float
    marginal_a_given_b: float
    marginal_b_given_a: float
    interaction_excess: float
    transition_class: str

    def to_dict(self) -> dict:
        return asdict(self)


def audit_conditioned_collective_transition(
    y_11: float,
    y_10: float,
    y_01: float,
    y_00: float,
    *,
    tol: float = 1e-6,
) -> ConditionedTransitionRead:
    """Apply the counterfactual anti-common-cause / anti-additive-sum bar (`B1C9-C07..C08`)
    using exact order-2 Möbius/Harsanyi interaction `Delta_int = Y_11 - Y_10 - Y_01 + Y_00`.
    """
    m_a = float(y_11) - float(y_01)
    m_b = float(y_11) - float(y_10)
    inter = float(y_11) - float(y_10) - float(y_01) + float(y_00)

    both_active = (abs(m_a) > tol) and (abs(m_b) > tol)
    if not both_active:
        cls = TRANS_UNILATERAL_OR_COMMON_CAUSE
    elif abs(inter) > tol:
        cls = TRANS_GENUINE_CONDITIONED
    else:
        cls = TRANS_ADDITIVE_ONLY

    return ConditionedTransitionRead(
        y_00=float(y_00),
        y_10=float(y_10),
        y_01=float(y_01),
        y_11=float(y_11),
        marginal_a_given_b=m_a,
        marginal_b_given_a=m_b,
        interaction_excess=inter,
        transition_class=cls,
    )


# ---------------------------------------------------------------------------
# 4. Five-Signal Non-Collapsible Governance Bridge (B4.C19)
# ---------------------------------------------------------------------------

def classify_member_governance_signal(
    *,
    stock_b: float,
    u_lat_norm: float,
    net_valence: float,
    slot_dread_max: float = 0.0,
    omega_floor_b: float = 0.02,
    vacancy_norm_tol: float = 1e-4,
    endorse_tol: float = 0.005,
    dread_dissent_tol: float = 0.05,
) -> str:
    """Map one member's exact white-box state to the 5-signal governance alphabet
    (`FederationSheafEpistemics.GovernanceNonCollapsibility`, `B4.C19`):
      * `stock_b <= omega_floor_b` -> `unheardSilence` (member locked in `Ω_e` floor)
      * `u_lat_norm <= vacancy_norm_tol` -> `vacancy` (referent seat unencoded)
      * `slot_dread_max >= dread_dissent_tol` or `net_valence <= -endorse_tol` -> `dissent`
      * `net_valence >= endorse_tol` -> `endorse`
      * otherwise -> `abstention`
    """
    if float(stock_b) <= omega_floor_b:
        return SIGNAL_UNHEARD_SILENCE
    if float(u_lat_norm) <= vacancy_norm_tol:
        return SIGNAL_VACANCY
    if float(slot_dread_max) >= dread_dissent_tol or float(net_valence) <= -endorse_tol:
        return SIGNAL_DISSENT
    if float(net_valence) >= endorse_tol:
        return SIGNAL_ENDORSE
    return SIGNAL_ABSTENTION


def audit_governance_from_members(
    signals_by_member: Mapping[str, str],
    *,
    quorum: int = 2,
) -> dict:
    """Evaluate `canonical_governance_rule` (`FederationSheafEpistemics`) over member signals."""
    ordered_ids = list(signals_by_member.keys())
    sigs = [signals_by_member[m] for m in ordered_ids]
    decision = canonical_governance_rule(sigs, quorum=quorum)
    counts = {
        SIGNAL_ENDORSE: sigs.count(SIGNAL_ENDORSE),
        SIGNAL_DISSENT: sigs.count(SIGNAL_DISSENT),
        SIGNAL_ABSTENTION: sigs.count(SIGNAL_ABSTENTION),
        SIGNAL_UNHEARD_SILENCE: sigs.count(SIGNAL_UNHEARD_SILENCE),
        SIGNAL_VACANCY: sigs.count(SIGNAL_VACANCY),
    }
    return {
        "n_members": len(ordered_ids),
        "quorum": int(quorum),
        "signals_by_member": dict(signals_by_member),
        "signal_counts": counts,
        "canonical_decision": decision,
    }


# ---------------------------------------------------------------------------
# 5. Live Multi-Agent Workbench Bridge (Plain Dicts; Zero workbench.py Import)
# ---------------------------------------------------------------------------

def audit_workbench_federation(
    states_by_id: Mapping[str, Mapping[str, Any]],
    soc_perms_by_id: Mapping[str, Sequence[int]],
    query_roster: Sequence[Tuple[str, int, int]],
    *,
    ground_truth: Optional[Sequence[float]] = None,
    visibility_masks: Optional[Sequence[Sequence[int] | Sequence[bool]]] = None,
    kin_alpha: float = 0.60,
    d_soc: int = 8,
    quorum: int = 2,
    coherence_tol: float = 0.02,
    truth_tol: float = 0.05,
) -> dict:
    """Run a zero-mutation white-box Federation sheaf + 5-signal governance audit over `N >= 2`
    live organism states across a shared roster of `(label, clan_id, indiv_id)` referents.
    """
    member_ids = list(states_by_id.keys())
    pre_hashes = {m: state_digest_sha256(states_by_id[m]) for m in member_ids}

    sigs = [kin_indiv_signature(c_id, i_id, alpha=kin_alpha, d_soc=d_soc) for _, c_id, i_id in query_roster]
    belief_vectors = []
    gov_signals_per_query: dict[str, dict[str, str]] = {lbl: {} for lbl, _, _ in query_roster}
    per_member_summary: dict[str, dict[str, Any]] = {}

    for m in member_ids:
        st = states_by_id[m]
        sp = soc_perms_by_id[m]
        b_vec = []
        reads_m = {}
        for q_idx, (lbl, _, _) in enumerate(query_roster):
            full_s, c_s, i_s = sigs[q_idx]
            rd = project_directed_channel(st, full_s, sp, clan_component=c_s, indiv_component=i_s)
            b_vec.append(rd.net_valence)
            gov_signals_per_query[lbl][m] = classify_member_governance_signal(
                stock_b=rd.stock_b,
                u_lat_norm=rd.u_lat_norm,
                net_valence=rd.net_valence,
                slot_dread_max=rd.slot_dread_max,
            )
            reads_m[lbl] = {
                "u_lat_norm": round(rd.u_lat_norm, 5),
                "net_valence": round(rd.net_valence, 5),
                "rew_fast": round(rd.rew_fast, 5),
                "rew_slow": round(rd.rew_slow, 5),
                "rew_total": round(rd.rew_total, 5),
                "pain_fast": round(rd.pain_fast, 5),
                "pain_slow": round(rd.pain_slow, 5),
                "pain_total": round(rd.pain_total, 5),
                "cancellation_ratio": round(rd.cancellation_ratio, 5),
                "stock_b": round(rd.stock_b, 4),
                "s_gate": round(rd.s_gate, 5),
                "integrity_stock": None if rd.integrity_stock is None else round(rd.integrity_stock, 5),
                "evid_hear_norm": None if rd.evid_hear_norm is None else round(rd.evid_hear_norm, 5),
            }
        belief_vectors.append(b_vec)
        per_member_summary[m] = reads_m

    sheaf = audit_belief_sheaf(
        member_ids,
        belief_vectors,
        ground_truth=ground_truth,
        visibility_masks=visibility_masks,
        coherence_tol=coherence_tol,
        truth_tol=truth_tol,
    )
    gov_by_query = {
        lbl: audit_governance_from_members(gov_signals_per_query[lbl], quorum=quorum)
        for lbl, _, _ in query_roster
    }

    for m in member_ids:
        if state_digest_sha256(states_by_id[m]) != pre_hashes[m]:
            raise RuntimeError(f"audit_workbench_federation mutated state of {m!r}")

    return {
        "member_ids": member_ids,
        "query_labels": [lbl for lbl, _, _ in query_roster],
        "sheaf_audit": sheaf.to_dict(),
        "governance_by_query": gov_by_query,
        "member_channel_matrix": per_member_summary,
        "zero_mutation_verified": True,
    }


__all__ = [
    "FED_REGIME_COLLECTIVE_HALLUCINATION",
    "FED_REGIME_GROUNDED_COHERENT",
    "FED_REGIME_INCOHERENT_OR_CAPTURED",
    "FED_REGIME_SHARED_BLIND_SPOT",
    "FED_REGIME_UNGROUNDED_COHERENT",
    "TRANS_ADDITIVE_ONLY",
    "TRANS_GENUINE_CONDITIONED",
    "TRANS_UNILATERAL_OR_COMMON_CAUSE",
    "ConditionedTransitionRead",
    "FederationSheafRead",
    "audit_belief_sheaf",
    "audit_conditioned_collective_transition",
    "audit_governance_from_members",
    "audit_third_chart_rescue",
    "audit_workbench_federation",
    "certify_cutset_suppression",
    "classify_member_governance_signal",
]
