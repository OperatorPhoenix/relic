# Book 1, Chapter 9 (`B1.C9`) — Federations (`RELIC 2.0`)

**Provenance:** Modernized from RELIC 1.0 *Book 1, Chapter 9: Federations* (RELIC 1.0 Book 1 archival baseline lines `3419–3969`, `34` claims `B1C9-C01`–`B1C9-C34`).
**Editorial Scope (Book 1 Math Standard):** Book 1 retains strictly the **substrate-neutral mathematical and sheaf-theoretic physics** of bounded `N`-agent coordination closures. Anthropomorphic maturity stage narratives (*Intent / Coherent / Proven* quotes, uncalibrated multipliers), crisis-coalition sociology (*"repelling a tyrant"*), political/authoritarian essays, and organizational design patterns (*Testament Protocol, Compassionate Ejection, "Death is not failure"*) are explicitly relocated to Book 2 or Book 3/4 in the claim ledger below — zero silent drops.
**Formal Backing (`0 sorry`, `[propext, Classical.choice, Quot.sound]`, `NO DATA` general-law extent):**
- `Relic.FederationModern` (`11` theorems: `N = 2` Möbius interaction excess vs. additive/unilateral sums, `N = 3` pairwise-satisfiable / jointly-infeasible `FD1` gap, `FD1` vs. `V_F` collective hallucination, universal shared blind-spot floor, 3rd-chart strict coverage rescue vs. redundant-chart non-rescue, 3-cycle `3×` cutset suppression amplification).
- `EconomicNetworks.SelfReference.FederationSheafEpistemics` (exact cellular-sheaf Hodge decomposition, non-collapsible 5-signal governance).
- `Relic.Book1FederationsModern` (`6` theorems: majority-aggregation escape from `FD1`, accessible-member bound and 4-corner observer-relative `V_F` vs. `V_ext` independence, asymptotic slowest-carrier persistence dominance, carrier-partition memory conservation separating losing carriers from erasure, rolling-window functional lapse vs. persistent cumulative history).
- Companion Phase 2 synthesis: [`02_federations.md`](02_federations.md).

---

## §9.1 Bounded `N`-Agent Closures & The `N = 2` vs. `N ≥ 3` Resolution (`B1C9-C01`–`C08`)

1. **Virtual Entity Without Phantom Substrate (`B1C9-C01`, `C02`, `C20`).** A Federation `F = (Members, N_F, Σ_F, Boundary_F)` introduces **zero `(N+1)`-th substrate**: `N` members occupy `N` disjoint state spaces (`S_1, …, S_N`). The Federation topology `T_F` is the space of **Global Sections** — collective tuples `{s_i}` jointly compatible across inter-member transition maps `R_ij` on shared co-referenced context `E ⊆ EDC_ont`. Unlike a bare coupled-agent pattern (Chapter 8), a Federation carries a **three-object closure**:
   - **(1) Boundary `Boundary_F`:** Membership domain separating inside from outside (`B1C9-C03`).
   - **(2) Collective Update Operator `δ_F`:** Distributed aggregation/transition rule implemented across members, not reducible to any single member's `δ_i`.
   - **(3) `FD1`-Coherent State Space `T_F`:** Jointly compatible Global Sections across all member constraints.
2. **`δ_F` Does Not Certify `FD1` Invariance (`B1C9-C04`, `Book1FederationsModern.lean`).** The update operator `δ_F` and the coherent state space `T_F` are strictly distinct objects: `majority_aggregation_escapes_fd1` proves (via the Discursive Dilemma over `Fin 3 → Bool × Bool × Bool`) that even when **every individual member** satisfies `r = p ∧ q`, coordinatewise majority `δ_F` maps the profile to `(true, true, false) ∉ T_F`. A governance/update audit and a state-validity audit are non-substitutable.
3. **Exact `N = 2` vs. `N ≥ 3` Cardinality Split (`B1C9-C05`, `C07`, `C08`, `FederationModern.lean` — Repairing `B1C9-B03`):**
   - **`N = 2` Minimal Conditioned Transition Bar (`C07`, `C08`):** For any 2-agent transition outcome `Y : Bool × Bool → ℝ`, every additive sum (`mobiusInteraction2_additive_zero`) and every unilateral / common-cause process (`mobiusInteraction2_unilateral_A_zero`, `mobiusInteraction2_unilateral_B_zero`) has exact `0` order-2 Möbius interaction excess `Δ_int(Y) = Y(1,1) − Y(1,0) − Y(0,1) + Y(0,0) = 0`, whereas genuine conditioned collective transitions satisfy `Δ_int(Y) ≠ 0` (`n2_conditioned_interaction_separates_additive`). Unilateral observation, uncoordinated crowds, and dissolved patterns fail this bar (`C08`). Live `FED-2` (`Δ_int = −0.0096 ≠ 0`, competitive interference) confirms existence is a structural coupling bar, never a cooperative-health verdict.
   - **`N = 3` First Pairwise-vs-Joint `FD1` Obstruction (`C05`):** Three members is the exact minimum cardinality where every pair is locally compatible yet NO global section satisfies all edges jointly (`n3_pairwise_satisfiable_jointly_infeasible`) and cyclic sheaf cohomology `dim H¹ > 0` first arises.
4. **Two-Part Per-Execution Closure vs. Open Aggregate Regime (`B1C9-C06`).** Each individual `δ_F` execution composes member-local updates strictly through shared `E` plus aggregation (no hidden cross-member force). Multi-cycle aggregate trajectories (convergence, polarization, capture, fracture) remain an explicitly **open emergent dynamical regime**.

---

## §9.2 Non-Homogenizing State Vector, Visibility Bounds & Graph Complexity (`B1C9-C09`–`C14`)

1. **Coordination Readouts, Never Member Averages (`B1C9-C09`, `C12`).** `Σ_F = (V_F, C_F, M_F, S_F)` is read over the coordination projection / `δ_F`:
   - **`V_F` (Internal Correspondence, `B1C9-C10`):** Dependent-subset type bounded by routed member observations (`V_F ⊆ ⋃_i (V_i routed through R_ij)`, no God's-Eye apparatus). Strictly independent of internal `FD1` consistency (`fd1_coherence_independent_of_vf_truth`); any blind spot shared by all members enforces a universal error floor `|gt| > 0` (`shared_blind_spot_universal_floor`).
   - **`V_ext(X → F)` (Observer-Relative External Visibility, `B1C9-C11`, `Book1FederationsModern.lean`):** Bounded by the member subset `acc_X ⊆ M` accessible to external observer `X` (`vext_bounded_by_member_union`), strictly independent of internal `V_F`, and observer-relative across distinct access subsets (`vf_vext_independence_and_observer_relativity`).
   - **`C_F`, `M_F`, `S_F` (`B1C9-C12`):** `C_F` sums member participation and coordination overhead; `M_F` is strictly non-homogenizing (collective transitions and heterogeneous member histories are never averaged); `S_F` is collective update demand summarized by `(S_max, S_var, S_avg)`.
2. **Communication-Graph Inertia Scaling (`B1C9-C13`, Repaired).** Response latency `I_F` increases with member count, communication graph diameter, protocol depth, and link latency. Exact graph-family tradeoffs replace RELIC 1.0's sloppy `"mesh O(log N)/O(N²)"` row and cut its uncalibrated `1.0–10.0+` table:
   - **Chain / Ring:** diameter `O(N)`, edges `O(N)`.
   - **Star (Hub-and-Spoke):** diameter `O(1)`, edges `O(N)` (hub degree/load `O(N)`).
   - **Balanced Tree / Hypercube / Expander:** diameter `O(log N)`, edges `O(N)` to `O(N log N)`.
   - **Complete Clique (`K_N`):** diameter `O(1)`, edges `O(N²)`.
3. **Distributed Integration & Windowed Functional Observables (`B1C9-C14`, `C15`, `C16`, `C17`):**
   - A federated integration event is distributed across participating members; nested boundaries permit higher-order compositions (`C14`, qualified in `§9.5`).
   - **Three Parameterized Windowed Observables (`C15`, `C16`):** Parameterized by substrate thresholds `(θ_V, θ_D)` and rolling window `Δt > 0`, define pairwise visibility coverage `V_coord(F, t)`, `FD1`-invariance rate `D_stable(F, t, Δt)`, and perturbation-recovery count `R_recov(F, t, Δt)`, forming nested predicates `P1 (V_coord > θ_V) ⊇ P2 (P1 ∧ D_stable > θ_D) ⊇ P3 (P2 ∧ R_recov > 0)`.
   - **Windowed Non-Monotonicity vs. Persistent History (`C16`, `Book1FederationsModern.lean`):** Rolling-window functional predicates are non-monotonic in time — `windowed_recovery_lapses_while_history_persists` proves any event at `tEvent` exits `[t − Δt, t]` for all `t > tEvent + Δt` even while monotone cumulative history `M_F` remains strictly positive. Exogenous forcing transiently elevating `V_coord` / `D_stable` does not certify autonomous post-forcing invariance (`C17` math kernel). *(Anthropomorphic lifecycle labels, uncalibrated multipliers, and crisis-coalition narratives are relocated to Book 2.)*

---

## §9.3 Local Structure, Distributed Persistence & Orthogonal Failure Loci (`B1C9-C18`–`C27`)

1. **Local Realization & Boundaries as Operators (`B1C9-C18`, `C19`, `C20`).** Internal (`R_internal`), external (`R_external`), and cross-Federation (`R_FF`) channels are strictly analytical roles realized by local member channels + shared `E` coupling (zero spanning objects). Boundaries are not a 5th invariant — they act as `V/C/M/S` operators (`filter`, `gate`, `wall`). Aggregation `N_F = A({N_i}, Bound_F, …)` is a typed non-homogenizing Atlas interface with zero phantom `(N+1)`-th chart.
2. **Distributed Slowest-Carrier Persistence & Collective `R_F / Ω_F` (`B1C9-C21`, `C22`, `C23`, `C24`):**
   - Collective update demand splits into `S_F = S_F_structural + S_F_acute`; cross-Federation propagation scales monotonically with channel visibility `V` and shared `M` (`C22`).
   - **Slowest-Carrier Asymptotic Dominance (`C21`, `Book1FederationsModern.lean`):** Under geometric carrier decay `r_i ^ t * w_i`, `slowest_carrier_dominates_envelope` proves there exists a finite horizon `T : ℕ` after which the strictly slowest-decaying carrier dominates every faster carrier simultaneously.
   - **Federation `R_F / Ω_F` Partition (`C23`):** Downstream of the closure re-typing `F` as an agent, Chapter 7's mandate partition applies at Federation scale; sealing is a `δ_F`-level property, so collective `Ω_F` can persist even while individual members remain internally reflective (`R_i`).
   - **Qualitative Dynamical Regimes (`C24`, Count Demoted):** RELIC 1.0's six stability labels (*stable, metastable, brittle, drift, ruptured, collapsed*) are qualitative dynamical regimes rather than a derived 6-element theorem.
3. **Orthogonal `2 × 2` Failure Loci (`B1C9-C25`, `C26`, `C27` — Repairing `B1C9-B06`):**
   Because internal `FD1` consistency and external `V_F` correspondence are independent predicates, collective failure splits across two orthogonal axes (replacing RELIC 1.0's contradictory `"Collective Pathology = FD1 Failure"` header):
   - **Collective Hallucination (`C26`):** `FD1` **intact** ∧ `V_F` **failed** (`fd1_coherence_independent_of_vf_truth`: `0` internal disagreement with `2|gt| > 0` external error).
   - **Suppressed-Visibility Incoherence / Cutset Capture (`C25`):** `FD1` **violated** ∧ `V_F` **suppressed** (`cycle3_harmonic_energy_lower_bound`, `cycle3_cutset_zero_observed_nonzero_hidden`: suppressing 1 edge on a unit-frustrated 3-cycle achieves `0` observed residual while concentrating `9 = 3 × 3` hidden residual on the suppressed edge — exact `3×` amplification).
   - **Static Diversity Closure (`C27`, `B1C9-B07`):** Independent overlapping charts strictly close dyadic coverage blind spots (`third_chart_strict_blind_spot_rescue`, `1 → 0`), whereas redundant charts close none (`redundant_third_chart_no_rescue`). Live `FED-3` (`coverage_rescue = true`, `accuracy_rescue = false`) confirms chart diversity is a **static coverage prerequisite**, never an automatic accuracy or dynamic convergence guarantee.

---

## §9.4 Fracture, Carrier Memory Conservation & Graph Transformations (`B1C9-C28`–`C30`)

1. **Federation Death = Atlas Fracture (`B1C9-C28`).** A Federation terminates iff no active coordination graph connects `≥ 2` members (`active` = executed within window or currently enabled with maintained routing). High `S_F` while connected is a living state (`High S_F ≠ Death`).
2. **Carrier-Mediated Memory Conservation (`B1C9-C29`, `Book1FederationsModern.lean`).** Structural transitions (dissolution, split, merger) cannot delete deformations stored inside surviving member substrates (`S_i`). `losing_carriers_conserves_memory_without_erasure` proves that for any nonnegative carrier memory distribution with `∃ c ∈ S, m c > 0`, a boundary partition can yield a successor subset carrying `0` memory mass (appearing memory-clean) while conserving `100%` of the positive mass inside the departed carriers (`F4b`: losing carriers relocates memory without erasing history; ordinary temporal decay remains distinct).
3. **Atlas-Transformation Signature (`B1C9-C30`, Repaired).** Replacing RELIC 1.0's false `"exhaustive 7"` claim (`line 3851`, which omits `1 → 0` dissolution, `1 → 1` membership turnover, and `2 → 2` member exchange), structural transitions are classified by the **4-tuple signature `(k_in, k_out, μ, boundary_retention)`**. *Mitosis, Budding, Spawning, Fission, Merger, Coalition,* and *Absorption* are named canonical instances within that signature space, with per-pattern transition dynamics substrate-dependent. *(Normative transition protocols — Testament Protocol, Compassionate Ejection, "Death is not failure" — are relocated to Book 3/4.)*

---

## §9.5 Scale Recursion, Institutional Handoff & Operational Testbed (`B1C9-C31`–`C34`)

1. **Recursive Closure & Observational Agency Boundary (`B1C9-C31`, `C32`, `B1C9-B09`).** Reapplying `(Boundary_F, δ_F, FD1)` allows a closed Global Section to serve as a member in a higher-order Atlas (`R_F/Ω_F` and `R_{F→F'}` follow recursively with zero new primitives and nested boundaries retained). The three collective-agency indicators (coordination channels, synchronization `δ_F`, unified execution) remain explicitly **observational re-typing criteria**, not a mechanical proof that closure produces agency.
2. **Institutional Constraint Handoff (`B1C9-C33`).** Chapter 9 owns active coordination; fossilized `M_eval` terrain persisting after active coordination dissolves hands off to Chapter 10 (`EDC`).
3. **Operational Collective Testbed (`B1C9-C34`, Upgraded).** Upgraded from a forward proposal to live `PHYSIS` `N = 3` verification receipts (`CommonsWorld` / `EmbodiedCommonsWorld` — `FED-1` `4.08×` sheaf disagreement jump and non-collapsible 5-signal `deferSilence`, `FED-2` `Δ_int = −0.0096`, `FED-3` zero-shortcut `threeChartOverlapMask` coverage rescue vs. calibration limit, `EMB-4` autonomous 5-seed audio blind-spot closure) with zero engineered collective primitives. *(RELIC 1.0's stale `RC10 / P_σ` circular dependency footnote is retired in favor of Chapter 8's conjugation-invariant ecological flux deconjugation.)*

---

## Complete `B1.C9` Claim Ledger (`34/34`)

| Claim ID | Legacy Topic (RELIC 1.0 Book 1 archival baseline) | RELIC 2.0 Disposition | Target / Formal Anchor |
| :--- | :--- | :--- | :--- |
| `B1C9-C01` | Federation as virtual entity / Global Section (`§9.1`) | `KEEP` | Book 1 `§9.1` (zero `N+1` phantom substrate) |
| `B1C9-C02` | Federation closure vs. bare coupled-channel pattern (`§9.1`) | `KEEP` | Book 1 `§9.1` |
| `B1C9-C03` | Three Closure Objects: Boundary, `δ_F`, `FD1` (`§9.1`) | `KEEP` | Book 1 `§9.1` |
| `B1C9-C04` | `δ_F` updates without certifying `FD1` invariance (`§9.1`) | `KEEP_AND_PROVE` | Book 1 `§9.1` (`majority_aggregation_escapes_fd1`) |
| `B1C9-C05` | First pairwise-vs-joint `FD1` gap at `N = 3` (`§9.1`) | `REPAIR_AND_PROVE` | Book 1 `§9.1` (`n3_pairwise_satisfiable_jointly_infeasible`, resolves `B1C9-B03`) |
| `B1C9-C06` | Per-execution closure vs. open aggregate co-evolution (`§9.1`) | `KEEP` | Book 1 `§9.1` |
| `B1C9-C07` | Minimal `N = 2` existence bar & conditioned transition (`§9.1`) | `REPAIR_AND_PROVE` | Book 1 `§9.1` (`mobiusInteraction2_*`, `n2_conditioned_interaction_separates_additive`, `FED-2`) |
| `B1C9-C08` | Non-Federation exclusions: unilateral, crowd, dissolved (`§9.1`) | `KEEP_AND_PROVE` | Book 1 `§9.1` (`mobiusInteraction2_unilateral_*_zero`, `mobiusInteraction2_additive_zero`) |
| `B1C9-C09` | Non-averaged `Σ_F`; `FD1` vs. `V_F` independence (`§9.1`) | `KEEP_AND_PROVE` | Book 1 `§9.2` (`fd1_coherence_independent_of_vf_truth`) |
| `B1C9-C10` | Dependent-subset `V_F` bound; no God's-Eye (`§9.1`) | `KEEP_AND_PROVE` | Book 1 `§9.2` (`shared_blind_spot_universal_floor`) |
| `B1C9-C11` | `V_F` vs. observer-relative `V_ext(X → F)` (`§9.1`) | `KEEP_AND_PROVE` | Book 1 `§9.2` (`vext_bounded_by_member_union`, `vf_vext_independence_and_observer_relativity`) |
| `B1C9-C12` | Scale semantics of `C_F`, non-homogenizing `M_F`, `S_F` (`§9.1`) | `KEEP_AND_TIGHTEN` | Book 1 `§9.2` |
| `B1C9-C13` | Federation Inertia `I_F` & topology scaling laws (`§9.1`) | `REPAIR_AND_TIGHTEN` | Book 1 `§9.2` (fixed graph-family bounds; cut uncalibrated `1.0–10.0+` table) |
| `B1C9-C14` | Distributed integration event & fractal hierarchy (`§9.1`) | `KEEP` | Book 1 `§9.2` + `§9.5` |
| `B1C9-C15` | Windowed operational observables vs. Maturity stage labels (`§9.2`) | `SPLIT_KEEP_MATH_RELOCATE_LIFECYCLE` | Windowed `(V_coord, D_stable, R_recov)` in Book 1 `§9.2`; *Intent/Coherent/Proven* narrative & multipliers → Book 2 |
| `B1C9-C16` | Rolling-window regression/lapse vs. persistent `M_F` (`§9.2`) | `KEEP_AND_PROVE` | Book 1 `§9.2` (`windowed_recovery_lapses_while_history_persists`) |
| `B1C9-C17` | Formation via Shared Resistance / *"repelling a tyrant"* (`§9.2`) | `RELOCATE_TO_BOOK2` | Book 2/3 (1-line forced-vs-autonomous invariance note kept in Book 1 `§9.2`) |
| `B1C9-C18` | Analytical channel roles preserving locality (`§9.3`) | `KEEP` | Book 1 `§9.3` |
| `B1C9-C19` | Boundaries as `V/C/M/S` operators, not 5th invariant (`§9.3`) | `KEEP` | Book 1 `§9.3` |
| `B1C9-C20` | Non-homogenizing Atlas aggregation, zero phantom chart (`§9.3`) | `KEEP_AND_TIGHTEN` | Book 1 `§9.3` (typed interface) |
| `B1C9-C21` | Federation strain & slowest-carrier inhibition persistence (`§9.4`) | `KEEP_AND_PROVE` | Book 1 `§9.3` (`slowest_carrier_dominates_envelope`); soft repair maxims → Book 2 |
| `B1C9-C22` | Cross-Federation strain propagation monotonicity (`§9.4`) | `KEEP_AND_TIGHTEN` | Book 1 `§9.3` |
| `B1C9-C23` | Federation `R_F / Ω_F` partition; `δ_F`-level sealing (`§9.4`) | `KEEP` | Book 1 `§9.3` |
| `B1C9-C24` | Six Stability Classes (`§9.4`) | `DEMOTE_COUNT` | Book 1 `§9.3` (qualitative dynamical regimes; flagged for Book 1 unification) |
| `B1C9-C25` | Suppressed-visibility incoherence / Capture (`§9.4`) | `REPAIR_AND_PROVE` | Book 1 `§9.3` (`cycle3_cutset_zero_observed_nonzero_hidden`, `2×2` failure-locus repair); political essays → Book 3/4 |
| `B1C9-C26` | Collective Hallucination (`FD1` intact ∧ `V_F` failed) (`§9.4`) | `REPAIR_AND_PROVE` | Book 1 `§9.3` (`fd1_coherence_independent_of_vf_truth`, resolves `B1C9-B06`) |
| `B1C9-C27` | Static Diversity Closure vs. dynamic open regime (`§9.4`) | `KEEP_AND_PROVE` | Book 1 `§9.3` (`third_chart_strict_blind_spot_rescue`, `redundant_third_chart_no_rescue`, live `FED-3`) |
| `B1C9-C28` | Federation Death = Atlas Fracture (`High S_F ≠ Death`) (`§9.5`) | `KEEP_AND_TIGHTEN` | Book 1 `§9.4` (Slack anecdote cut) |
| `B1C9-C29` | Carrier-mediated `M` conservation / losing carriers (`§9.5`) | `KEEP_AND_PROVE` | Book 1 `§9.4` (`losing_carriers_conserves_memory_without_erasure`) |
| `B1C9-C30` | Atlas-Transformation signature vs. false *"exhaustive 7"* & transition design patterns (`§9.5`) | `REPAIR_AND_RELOCATE_NORMS` | 4-tuple signature `(k_in, k_out, μ, boundary_retention)` in Book 1 `§9.4`; *Testament Protocol / Compassionate Ejection* → Book 3/4 |
| `B1C9-C31` | Recursive closure re-typing across scales (`§9.6`) | `KEEP_AND_TIGHTEN` | Book 1 `§9.5` |
| `B1C9-C32` | Observational agency criteria vs. mechanical derivation (`§9.6`) | `KEEP` | Book 1 `§9.5` |
| `B1C9-C33` | Institutional constraint layer handoff to Ch 10 (`§9.6`) | `KEEP` | Book 1 `§9.5` |
| `B1C9-C34` | Operational Collective Testbed (`§9.7`) | `UPGRADE_OPERATIONAL` | Book 1 `§9.5` (`PHYSIS` `FED-1..3`, `EMB-4`; care/Steel bullet → Book 3/4) |


---

## One-Law Uniform-Substrate Cross-Reference (v2.3)

Cross-referencing Chapter 10 (*Federations*, legacy `B1.C9`) against the Pure One-Law Uniform Dynamical Substrate extends the `N = 2` vs. `N = 3` phase transition, sign-bisects multi-cycle collective convergence, and adds asynchronous Byzantine quorum and cooperative-game leverage ceilings (`0 sorry`, `[Classical.choice, Quot.sound, propext]`):

1. **Sub-Unity Triadic Coalition Lock (`N = 2` Decay vs. `N = 3` Self-Sustaining Bloc):** Under uniform sub-unity triadic coupling ($g = 0.75 < 1$), isolated two-actor pairs decay without external pressure whereas three-actor mutual-reinforcement blocs self-lock — adding a fifth independent dynamical instantiation of Book 1's `N = 2` vs. `N = 3` Spine alongside `n3_pairwise_satisfiable_jointly_infeasible` and `cycle3_cutset_zero_observed_nonzero_hidden`.
2. **Sign-Bisected Collective Convergence & Clockless `3f + 1` Byzantine Quorum (`OneLawSteeringFoundationsPart7.lean`, `OneLawSteeringFoundationsPart9.lean`):** Topological 3-cycle chirality alone does *not* prevent multi-agent convergence: under positive-cone divisive shunting ($s_e \in \{0, +1\}$, resource dilution / congestion), $N$-player polymatrix games contract globally in $\ell_\infty$ at payoff-uniform rate $g/(4g_L)$ per unit shunt (`r38_n_player_polymatrix_shunt_game_global_contraction_bans_cycles`), and even a directed cyclic 3-player shunt ring contracts globally to a unique symmetric Nash equilibrium (`r38_positive_cone_cyclic_3player_shunt_ring_contractive_nash_stability`) — whereas flipping cyclic coupling from pure shunting (`s_e = 0`) to subtractive extraction (`s_e = -1`) ignites a permanent non-negative Period-6 Rock-Paper-Scissors limit cycle inside `[0, 1)^3` (`r38_signed_rps_nonnegative_period6_limit_cycle_at_canonical_tau`, `r38_signed_rps_zero_pure_boolean_equilibrium_across_all_8_corners`). Under asynchronous per-recipient equivocation, $N \le 3f$ and $2f + 1$ simple majority split brain (`r37_bft_3f_plus_1_quorum_intersection_and_3f_impossibility_wall`, `r37_bft_canonical_3of4_margin_vs_3f_split_brain_converse`), whereas $N = 3f + 1,\ q = 2f + 1$ positive-cone quorums hold `0.0` false commit under arbitrary traitor surges and converge under weakly-fair scheduling (`r37_bft_quorum_all_time_async_zero_consensus_under_unbounded_traitors`, `r37_bft_quorum_all_time_async_one_consensus_under_arbitrary_byzantine_churn`, `r29_weakly_fair_async_lyapunov_liveness_metatheorem`).
3. **Calcified-Core Immunity, Double-Pillar Masking & Underdog Bloc Pivotality (`TwoBlocPivotality.lean`, `ClosureShapleyBudget.lean`):** Multiplexed overlapping coalitions reproduce Chapter 4's external-force shielding and Chapter 7's first-order saturation masking (`theia_secondOrderMobius_separates_conjunctionFromRedundantWings`). In two-bloc monotone games where minority bloc $A$ has zero solo payoff (`v(S) = 0` for all `S ⊆ A`), $A$'s sharp maximum Shapley leverage reaches **`3/5` (`60.0%`)** at `3 vs 3` and **`5/7` (`71.43%`)** at `3 vs 4` (`exact_shuffle_grid_maximum`, `shapley_eq_uniform_order`), while relaxing cross-bloc victory thresholds non-monotonically *lowers* $A$'s share (`3/10`, `9/20`, `17/35`), and overlapping partial observations under a bounded synergy budget lock relative attribution order (`closure_shapley_max`) without $2^N$ subset enumeration.
