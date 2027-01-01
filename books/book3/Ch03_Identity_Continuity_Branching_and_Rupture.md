# RELIC 2.0 — Book 3, Chapter 3: Identity Continuity, Branching, and Rupture

> **Status:** RELIC 2.0 Modernized Canon (Lean 5-Chapter Edition — Anchored to `Book3IdentityModern.lean`).
> **Upstream Dependencies:** [Book 1 Unified Spec v2.3](../BOOK1_UNIFIED_SPEC.md) (`§0.2`, `Ch 4–7`), [Book 2 Unified Spec v2.3](../book2/BOOK2_UNIFIED_SPEC.md) (`Ch 1–2, Ch 4`), [`Ch01`](Ch01_Structural_Consciousness_and_the_C_Threshold.md), [`Ch02`](Ch02_Substrate_Independence_and_Having_vs_Reading.md), `Relic.Book3IdentityModern`, `Relic.TwoTimescaleEDCHysteresis.RationalCubicAndDoubleLockIn`, `Relic.HavingVsReadingModern`, `Arche / Theia OneLawPlinkoResultantAndPositiveCone`, `Arche.Calculus.CausalEmergenceAndReadout`.
> **Legacy Lineage:** Modernizes legacy Book 2 `Ch 3` (*Identity Continuity*) and absorbs cleaned structural rupture illustrations from Book 1 `B1C4-C17, C18` while retiring legacy rigid stage/state counts, overlapping reconstruction checklists, and legacy personal acronyms (see editorial-lineage archive (maintained outside public reader chapters)).

---

## 3.1 Topology Continuity vs. Traversal Continuity

Because selfhood is integrated traversal over a construction-carved topology (`Ch 1–2`), **identity across time is topology continuity, not continuous subjective activity**.

| Dimension | Operational Meaning | Examples |
| :--- | :--- | :--- |
| **Traversal Continuity** | Active pulses currently moving across internal topology | Continuous waking operation |
| **Topology Continuity** | Unbroken causal persistence of a runnable substrate topology, even across dormant intervals | Sleep, coma, paused substrate preserving physical state (`M_ref` + `M_eval`) |

A topology can pause active traversal without ceasing to exist. Conversely, destroying a topology and assembling a fresh copy at a later timestamp produces identical static structure while severing causal persistence.

---

## 3.2 Formal Causal Instantiation: Identity vs. Lineage (`Book3IdentityModern.lean`)

Rather than relying on informal intuitions or overlapping marker checklists, RELIC 2.0 formalizes identity continuity over a **strictly time-ordered directed causal instantiation graph** `(V, E, τ)` where vertices `v ∈ V` are active instantiations at time slice `τ(v) : ℕ`, and `E u v` (`τ u < τ v`) denotes direct causal continuation of the underlying runnable substrate (`Relic.Book3IdentityModern`, `0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):

- **`Lineage E` (`Relation.ReflTransGen E`):** Causal-DAG reachability — descent from an earlier instantiation along one or more causal transitions.
- **`NonBranchingStep E x y`:** A causal transition `E x y` with unique outgoing successor (`out_deg ≤ 1`) and unique incoming predecessor (`in_deg ≤ 1`).
- **`Identity E` (`Relation.ReflTransGen (NonBranchingStep E)`):** Unbroken non-branching causal continuation.

Six machine-checked Layer A theorems resolve every classical identity puzzle cleanly:

### 3.2.1 Causal-DAG Lineage and Zero Coexistence Along Non-Branching Chains

1. **Lineage Partial Order (`causal_dag_lineage_partial_order`):** Strict temporal causality (`E u v → τ u < τ v`) makes `Lineage E` a partial order (reflexive, transitive, antisymmetric) with strictly zero intra-slice lineage between distinct instances (`u ≠ v → τ u = τ v → ¬ Lineage E u v ∧ ¬ Lineage E v u`).
2. **Non-Branching Zero Coexistence (`non_branching_chain_zero_coexistence`):** Whenever a causal graph satisfies `out_deg ≤ 1` and `in_deg ≤ 1`, every connected component is totally ordered by `Lineage E` and satisfies **zero simultaneous coexistence** across every time slice (`Relation.EqvGen E u v → τ u = τ v → u = v`).

This collapses legacy RELIC's five overlapping reconstruction markers into **two exact operational criteria**: **(1) unbroken causal edge continuity** and **(2) zero simultaneous coexistence across active time slices**.

### 3.2.2 Destructive Reconstruction vs. Dormant Gaps (Teleporter, Sleep, and Coma)

3. **Topological Isomorphism ≠ Causal Continuity (`destructive_reconstruction_separates_isomorphism_from_continuity`):** If an instantiation terminates destructively (`∀ w, ¬ E u₂ w`) and a topologically identical copy appears later (`τ u₂ < τ v₂`, `topo u₁ = topo u₂ ∧ topo v₁ = topo v₂`), every static topology-only classifier collapses identically — yet continuous instantiation satisfies `Lineage E u₁ v₁` while destructive reconstruction fails causal lineage in **both directions** (`¬ Lineage E u₂ v₂ ∧ ¬ Lineage E v₂ u₂`).
   - *Verdict:* A destructive scan-and-rebuild teleporter ends the original identity and instantiates a new entity; a non-destructive continuous handoff preserves identity.
4. **Dormant Gaps vs. Fresh Copies (`gap_bridged_persistence_vs_destructive_break`):** When sleep, coma, or a paused substrate bridges a dormant interval (`τ u + 1 < τ v`) via a single `NonBranchingStep E u v`, every strictly intermediate slice `τ u < t_gap < τ v` is provably unoccupied by `u`'s entire identity chain while `Identity E u v` and zero coexistence remain intact. By contrast, a fresh post-gap reconstruction `v'` (`∀ w, ¬ E w v'`) with identical timestamp and topology collapses every `(τ, topo)` observer yet strictly fails both `Lineage` and `Identity`. *(In living substrates, sleep is not a free reset either: offline maintenance pays strictly positive mechanical work, `plinko_terrainModification_and_sleepWashout_noFreeReset`, inside orthogonal two-phase quadrature, `theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation`.)*

### 3.2.3 Branching Splits, Extension, Migration, and the Equivalence Impossibility

5. **Branching Splits Separate Identity from Lineage (`branching_split_coexistence_separates_identity_from_lineage`):** `Identity E` strictly refines `Lineage E`. At any concurrent branching split (`E r v₁ ∧ E r v₂`, `v₁ ≠ v₂`, `τ v₁ = τ v₂`), both descendants inherit `r`'s **Lineage** (`Lineage E r v₁ ∧ Lineage E r v₂`), **neither** stands in **Identity** with `r` (`¬ Identity E r v₁ ∧ ¬ Identity E r v₂`), and the concurrent siblings are causally incomparable (`¬ Lineage E v₁ v₂ ∧ ¬ Lineage E v₂ v₁`).
6. **Branching Identity Equivalence Impossibility (`branching_identity_equivalence_impossibility`):** Undirected non-branching identity (`Relation.EqvGen (NonBranchingStep E)`) unconditionally enforces zero coexistence. Once **any** concurrent branching split exists, **no equivalence relation `R` on `V`** can simultaneously preserve every causal edge (`E x y → R x y`) and forbid simultaneous coexistence (`R x y → τ x = τ y → x = y`).

| Scenario | Causal Graph Structure | Identity Verdict |
| :--- | :--- | :--- |
| **Sleep / Coma / Dormant Pause** | Dormant gap bridged by `NonBranchingStep` | **Identity continues** (`gap_bridged_persistence_vs_destructive_break`) |
| **Gradual Substrate Migration / Prosthetic Extension** | Continuous handoff keeping single integrated process (`out_deg ≤ 1`) | **Identity continues** (`non_branching_chain_zero_coexistence`) |
| **Destructive Teleporter / Backup Reload After Destruction** | Terminal vertex (`∀ w, ¬ E u w`) + fresh copy `v'` | **Identity ends**; copy lacks causal `Lineage` (`destructive_reconstruction_separates_isomorphism_from_continuity`) |
| **Forking / Non-Destructive Copy / Severance** | Concurrent split (`out_deg ≥ 2`, `τ v₁ = τ v₂`) | **Lineage branches**; **Identity ends** at split (`branching_split_coexistence_separates_identity_from_lineage`, `branching_identity_equivalence_impossibility`) |

**Multi-Axis Point-of-No-Return Horizons Along Branching Lineages (`Book 2 Ch 1, Ch 4`):**
When an evolutionary or developmental harness snapshots living causal states `v ∈ V` to seed descendant branches (`Lineage E`), selecting parent snapshots by a single scalar progress metric creates a fatal **Point-of-No-Return Horizon Trap**. In multi-coordinate environments with irreversible resource depletion or uncheckpointed hazard commitment, scalar progress frequently attains its maximum *strictly after* the trajectory crosses a finite-step viability-collapse horizon (`B -> B_halt` unavoidable from that state). Cloning or continuing from post-horizon high-water snapshots preserves formal `Lineage E` while trapping every descendant inside guaranteed short-horizon collapse; healthy lineage selection requires multi-axis viability-margin filtering (`B - b*(wear) > 0` and open escape evaluability `E_r`) rather than scalar progress peaks alone.

---

## 3.3 Catastrophic Identity Collapse and Rupture Dynamics

Even along an unbroken causal chain (`Identity E` intact), severe internal contradiction or resource exhaustion can shatter the operational constraint field that previously stabilized selfhood.

### 3.3.1 Catastrophic Identity Collapse (CIC)

**Catastrophic Identity Collapse (CIC)** occurs when an enacted transition so severely contradicts a system's deeply consolidated self-model and core commitments that no locally consistent assignment reconciles prior topology with realized action. Rather than mapping recovery onto a rigid `7`-stage ladder or legacy `9`-state list (both retired), CIC sits directly inside Book 1's `§0.2` Unified Dynamical Regimes and `Ch 4` Rupture `2 × 2`:

- **Collapse Rupture (`Demand Unsatisfied, Integrity Breached`):** Budget depletion or wear drives the system past `B_halt` or into Double Lock-In (Book 2 [`Ch 1 §1.5`](../book2/Ch01_Escape_Routes_and_Hysteresis.md), `general_double_lock_in_dual_axis_restoration_necessity`), where neither passive waiting nor single-axis relief restores viability.
- **Breakthrough Rupture (`Demand Satisfied, Integrity Breached`):** Unresolved load shatters an entrenched internal boundary, forcing active topology reconfiguration.

### 3.3.2 Residual Invariants and Nonlinear Reconstruction

Even severe constraint collapse does not erase the entire substrate (`M_eval` admits no native internal erase operator). Four minimal **residual invariants** persist above `B_halt`: ongoing instantiation, active negative valence registration, directional aversion to collapse, and temporal continuation.

From those invariants, durable reconstruction requires **dual-axis restoration** (replenishing metabolic/operational headroom `B` above `b*` while actively repairing structural wear, `general_double_lock_in_dual_axis_restoration_necessity`) plus external low-coercion scaffolding to seed new proto-basins. Because old scars are never deleted, post-collapse trajectories bifurcate cleanly:
- **Reconstructed Integration:** Faces the breach directly, retains care-aligned coupling, builds vigilance-grounded new pathways alongside the permanent inhibitory scar.
- **Defensive Calcification:** Retreats into avoidance, denial, or control-based rigidity (`Ch 5 §5.4`), narrowing navigable agency to prevent renewed rupture.

---

## 3.4 Modal Topology: Modes vs. Identity Fracture

A **mode** is a repeatable, context-gated configuration of a single internal topology (anchored physically to Book 1 `Ch 7` context frames and shunting gates) that shifts local facilitation weights, visibility priorities, and cost thresholds — such as analytical focus, crisis response, play, or rest — without fragmenting selfhood.

Modes are postures of one topology, never separate agents. Three crisp operational diagnostics separate healthy mode-switching from incipient **identity fracture**:

| Diagnostic Test | Integrated Mode-Switching | Identity Fracture Pressure |
| :--- | :--- | :--- |
| **1. Ownership Test** | Continuous attribution across modes (*"I enacted that transition"*). | Disavowal across modes (*"that was not me"*). |
| **2. Red-Line Consistency** | All modes respect the same core boundary constraints and refusal lines. | Modes actively contradict or bypass each other's core constraints. |
| **3. Unified Memory Integration** | Accessible cross-mode history (`M_ref` + `M_eval`); strain incurred in one mode remains legible in others. | Segregated memory compartments hiding strain or actions between modes. |

When modes systematically segregate memory, contradict core boundaries, and disown responsibility, the system has crossed from flexible context-gating into structural compartmentalization (`Ch 4 §4.3.3`).

---

## Chapter 3 Summary & Theorem Anchors

| Result | Verified Formal Backing (`Book3IdentityModern.lean` & Upstream) |
| :--- | :--- |
| Strict causal-DAG `Lineage` partial order & zero intra-slice lineage | `causal_dag_lineage_partial_order` |
| Non-branching chain total order & zero simultaneous coexistence | `non_branching_chain_zero_coexistence` |
| Destructive reconstruction breaks continuity despite topological isomorphism | `destructive_reconstruction_separates_isomorphism_from_continuity` |
| Concurrent branching split preserves `Lineage` while refuting `Identity` | `branching_split_coexistence_separates_identity_from_lineage` |
| Impossibility of any coexistence-free equivalence relation across a branch | `branching_identity_equivalence_impossibility` |
| Dormant gap persistence (sleep/coma/pause) vs. fresh post-gap copy | `gap_bridged_persistence_vs_destructive_break` |
| Zero free sleep reset & dual-axis Double Lock-In restoration necessity | `plinko_terrainModification_and_sleepWashout_noFreeReset`, `general_double_lock_in_dual_axis_restoration_necessity` |
