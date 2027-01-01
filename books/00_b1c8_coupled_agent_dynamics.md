# Book 1, Chapter 8 (`B1.C8`) — Coupled Agent Dynamics (`RELIC 2.0`)

**Provenance:** Modernized from RELIC 1.0 *Book 1, Chapter 8: Relational Calculus (`RC`)* (RELIC 1.0 Book 1 archival baseline lines `2890–3418`, `36` claims `B1C8-C01`–`B1C8-C36`).
**Editorial Scope (Book 1 Math Standard):** Book 1 contains strictly the **substrate-neutral mathematical and dynamical physics** of disjoint agent topologies coupled through a shared environment. All human interpersonal channel taxonomies, ethological attachment patterns, romance/narrative tropes, care phenomenology, and adversarial conflict-strategy doctrine from RELIC 1.0 are explicitly relocated out of Book 1 to Book 2 (Phenomenology / Relational Experience) or Book 3/4 (Applied Ethics / Adversarial Strategy) in the claim ledger below — zero silent drops, zero interpretive prose inside Book 1.
**Formal Backing (0 `sorry`, `[propext, Classical.choice, Quot.sound]`, `NO DATA` general-law extent):**
- `Relic.RelationalCalculusModern` (`14` theorems: conjugation-invariant dual objective alignment, division of labor vs. exploitation, channel-severance collinearity mirage, exact 3-way `ℓ¹` misalignment decomposition, linear-bus bystander credit smearing vs. multi-encounter decorrelation, lag-0 vicarious self-cancellation vs. lag-1 eligibility transfer, countervailing no-reset repair fragility & quiescent scar inversion).
- `Relic.Book1CoupledAgentsModern` (`8` theorems: multi-step dyadic blind-spot persistence, cloned third-chart invariance, independent third-chart closure, 1-step world-forcing closure, multi-step boundary Hollowness opacity on routine slices, contrapositive off-equilibrium probe necessity, off-equilibrium separation witness, surface-invisible `V`-corrupting coupling).
- `Arche` simplicial-topology laws (Law 13 `FD3` sheltered-mediator cross-talk limit).
- Companion Phase 1 synthesis: [`01_relational_calculus.md`](01_relational_calculus.md).

---

## §8.1 Disjoint-Topology Coupling (`B1C8-C01`, `C02`, `C04`, `C05`, `C06`, `C09`, `C10`)

1. **Agent-Referent Specialization (`B1C8-C01`, `C04`).** Single-agent intentionality (Chapters 6–7) tracks a referent `r` via a local internal region `R_{A→r} ⊆ S_A` carrying `(V, C, M, S)`. Coupled Agent Dynamics specializes strictly to the case where the referent `r = B` is itself an agent. No new substance or primitive is introduced — only the typing `r = B`.
2. **De-Reification of Inter-Agent Substance (`B1C8-C02`, `C09`).** There is no ontological object situated *between* `A` and `B`. Disjoint internal state spaces (`S_A ∩ S_B = ∅`) interact exclusively through a shared physical/environmental boundary slice `E ⊆ EDC_ont`: motor outputs of `A` perturb `E`, entering sensory inputs of `B`, and conversely. The network union `L = ∪ L_{A_i → A_j}` is strictly an analytical collection of local internal regions, never a shared substrate.
3. **Locality & Asymmetry as Corollaries (`B1C8-C06`, `C10`).** Because `R_{A→B} ⊆ S_A` and `R_{B→A} ⊆ S_B` inhabit disjoint spaces (`S_A ∩ S_B = ∅`), `R_{A→B}` and `R_{B→A}` are structurally distinct objects. Four operational invariants follow immediately without extra axioms: (i) asymmetry is the structural default (symmetry requires active coordination), (ii) differential memory (`M_A ≠ M_B`), (iii) divergent expectations, and (iv) state autonomy (neither agent writes directly into the other's internal state).
4. **Four Structural Consequences of `r = B` (`B1C8-C05`).** Typing the referent as an agent introduces exactly four structural properties absent for non-agent referents:
   - *(1) Disjoint, mutually inaccessible internal state* (`S_A ∩ S_B = ∅`).
   - *(2) Perturbable / corruptible internal model* (`B` maintains an internal `V_B` updated from `E`, which `A`'s emissions into `E` can preserve or degrade — formally proved in `§8.4`).
   - *(3) Bidirectional coupling* (`B` maintains `R_{B→A} ⊆ S_B` and perturbs `E` in return).
   - *(4) Multi-chart / world-forcing blind-spot closure* (a shared observation kernel of a dyad cannot be broken by mutual confirmation alone — formally proved in `§8.4`).

---

## §8.2 Per-Step Coupling, Finite-Medium Interference & Open Co-Evolution (`B1C8-C07`, `C08`, `C17`, `C20`)

1. **Two-Part Reduction Boundary (`B1C8-C07`).**
   - *Per coupling step (closed):* Because `S_A ∩ S_B = ∅`, every single transition step is strictly the composition of single-agent update operators `U_A(s_A, π_A(e))` and `U_B(s_B, π_B(e))` mediated by the shared environment transition `stepE(e, act_A(s_A), act_B(s_B))`. There is no location for a hidden cross-agent mechanism.
   - *Multi-cycle aggregate co-evolution (open regime):* Whether iterated coupling converges, oscillates, co-drifts, or ruptures over arbitrary horizons is an explicitly **open emergent dynamical regime** — not closed by single-step composition. RELIC 2.0 supplies targeted multi-step theorems (blind-spot persistence, boundary opacity, multi-encounter decorrelation, quiescent scar inversion) and empirical coupled trajectories (`§8.5`), without claiming a universal aggregate fixed-point theorem.
2. **Operational Channel Frame & `V↓C` Coupling (`B1C8-C08`, `C17`, `C20`).**
   - Each local tracking region carries `R_{A→B}(t) = (V, C, M, S)` where:
     - **`V` (Operational Visibility)** is correspondence between `V_rep(A→B)` and the operationally accessible `B`-slice of `EDC_ont|_σ` — explicitly **not** direct observability of `B`'s private internal state `S_B`. Missing operational `B`-variables yield a **blind spot**; positing variables absent from the `B`-slice yields **hallucination**.
     - **`C` (Cost)** is traversal/maintenance expenditure inside `S_A`, coupled inversely to operational visibility (`V↓C`: higher `V` reduces interpretive cost).
     - **`M` (Memory)** is local `M_eval` facilitation/inhibition history.
     - **`S` (Strain)** is the driving demand to resolve expectation–observation mismatch (strictly distinct from accumulated unresolved load).
   - **Minimal Per-Step Update Interface (`B1C8-C20`):** An observed boundary event `π_A(e_t)` updates the local tracking state via `R_{A→B}(t+1) = U_A(R_{A→B}(t), π_A(e_t))`, linearizable to first order as `+(ΔV, ΔC, ΔM, ΔS)` when non-rupturing. For a tracking region to persist as a coherent dynamical object across time, it inherits Chapter 2's invariant viability requirements: stable referent identity (`M_ref`), operational observability (`V`), plastic updatability (`M_eval`), and budget-bounded cost (`C/B`).
3. **Proved Physical Laws of Multi-Referent & Cross-Boundary Updating:**
   - **Emergence from Unlabeled Interaction (`RC-Lens` Cell 7):** Internal referent regions `R_{A→B} ⊆ S_A` need not be pre-wired with peer IDs; they nucleate from unlabeled sensorimotor input (`W_enc_soc = 0`) whenever `B` causally perturbs `A`'s `E`-transitions.
   - **Finite-Medium Superposition Smearing vs. Decorrelation (`RelationalCalculusModern.lean`):** Inside a finite shared medium `S_A`, tracking multiple peers is a costly topological achievement, not free indexed storage. On a linear shared bus, co-presence smears strictly nonzero credit onto a passive orthogonal bystander in a single encounter (`bystander_superposition_credit_smearing`), uniquely resolved only by linearly independent multi-encounter decorrelation (`multi_encounter_injective_identifies_peers`, `two_encounter_decorrelation_recovers_bystander`) or nonlinear shunting / sheltered 2-tier partitioning (`SimplicialTopologyLaws.lean` Law 13 `FD3`).
   - **Lag-1 Temporal Eligibility Necessity for Observational Transfer (`RelationalCalculusModern.lean`):** Concurrent (lag-0) binding onto vicarious distress self-cancels identically (`lag0_vicarious_self_cancellation`); non-zero cross-agent hazard acquisition with zero standing-input runaway strictly requires lag-1 antecedent eligibility (`lag0_self_cancellation_vs_lag1_transfer`).
   - **Countervailing No-Reset Fragility & Quiescent Scar Inversion (`RelationalCalculusModern.lean`):** Re-stabilizing a negatively imprinted tracking region without erasure leaves opposed traces intact, opening a strictly wider perturbation fragility corridor `(base / (base + 2c), 1)` (`repaired_channel_fragility_window_strictly_wider`) and strictly inverting negative after any `n ≥ 1` quiescent steps whenever threat decay is slower than reward decay (`λ_pain < λ_rew`, `asymmetric_decay_flips_balanced_scar`, `asymmetric_decay_iterated_scar_dominance`). Combined with the embodied absorbing-floor bound (`RC-4` / `EMB-1`), passive unprompted recovery is impossible once driven below threshold.

---

## §8.3 Disjoint-Manifold Comparison & Dual Coupling Geometry (`B1C8-C21`–`C28`)

1. **Trajectory Alignment Is Relational & Vectorial (`B1C8-C21`, `C28`).** Alignment is a property of coupled trajectory motion — not a fifth invariant and not equal cost/strain. Cost symmetry and trajectory alignment are independent variables; observability `V` strictly gates whether motion can be compared.
2. **Disjoint Manifold Resolution & Closure of Open Item `D1` (`B1C8-C23`, `C24`, `C25`).**
   - Because `T_A` and `T_B` belong to disjoint manifolds, raw inter-agent vector angles are ill-typed.
   - **Subjective frame (internal):** Both `vec_self` and `vec_other_proj` reside in `S_A` and are compared unconditionally in `A`'s own dissipative cost-geometry metric `g` (Chapter 3).
   - **Objective frame (external — `Open Item D1` closed):** Rather than requiring an arbitrary extra metric on `E` over mixed-unit `(V, C, M, S)` tuples, RELIC 2.0 maps each agent's private motor/state coordinates into the shared ecological flux space `ℝ^d` on `E` via conjugation inverses `(σ_A⁻¹, σ_B⁻¹)`, yielding exact conjugation-invariant inner products and squared divergences (`deconjugate_permVec`, `dualAlignment_inner_conjugation_invariant`, `dualAlignment_sqDist_conjugation_invariant`).
   - **Structural directionality (`B1C8-C25`):** Directional coupling (`A→B ≠ B→A`) needs no new primitive; it is already carried by distinct local objects `R_{A→B} ≠ R_{B→A}` and intra-agent conservative cost asymmetry `-∇Φ`. (An asymmetric Bregman divergence `D_ψ` on `E` remains an explicitly optional, non-load-bearing frontier item.)
3. **Dual Objective Alignment (`B1C8-C22`, `C26` — Repairing RELIC 1.0's `1 − angle/π`).**
   - RELIC 1.0's single raw angle `1 − angle(P_A^σ(vec_A), P_B^σ(vec_B)) / π` fails three mathematical tests: (i) mixed-unit `(V,C,M,S)` coordinates are not dimensionally commensurable, (ii) raw cosine suffers the **Channel-Severance Collinearity Mirage** (`channel_severance_collinearity_mirage`: severing one coordinate of a non-collinear 2D pair collapses cosine to `1` while destroying joint ecological flux; live `RC-2` jumped `0.2265 → 1.0000` as cooperation collapsed `3 → 0`), and (iii) orthogonal fluxes (`cos = 0`) conflate complementary division of labor with unilateral exploitation.
   - **Repaired Dual Objective Alignment (`RelationalCalculusModern.lean`):**
     - **Axis 1 (Conjugation-Invariant Parallel Flux + Magnitude):** Deconjugated ecological flux inner product and squared distance on `E`, always paired with joint flux energy so channel collapse cannot masquerade as collinearity.
     - **Axis 2 (Bilateral Cross-Viability `(Δb_{B←A}, Δb_{A←B})`):** Formally proves that nonzero orthogonal fluxes can yield strictly positive bilateral viability (`division_of_labor_orthogonal_positive_viability`), cleanly separated from unilateral exploitation (`asymmetric_exploitation_separated_from_division`).
4. **Exact 3-Way Divergence Decomposition (`B1C8-C27`).** Apparent self-vs-model divergence obeys the exact triangle / `ℓ¹` upper bound (`three_way_misalignment_triangle_bound`, `three_way_misalignment_l1_bound`):
   `‖f_A − f̂_B‖₁ ≤ ‖f_A − f_B‖₁ + ‖f_B − f_B^{obs}‖₁ + ‖f_B^{obs} − f̂_B‖₁`
   separating **(1) true trajectory divergence**, **(2) boundary projection distortion**, and **(3) internal model error**, with all three regimes proved mutually independent (`three_way_misalignment_independent_regimes`).

---

## §8.4 Boundary Provenance Opacity, Hollowness, `V`-Corruption & Blind-Spot Closure (`B1C8-C05`, `C32` + Relocated Ch 7 §7.11)

1. **Multi-Step Dyadic Blind-Spot Persistence & Closure (`Book1CoupledAgentsModern.lean`, `§8.4` → Ch 9 Sheaf Bridge):**
   - **Inductive Persistence (`dyadic_shared_blind_spot_persists_all_steps`):** For any two states `e₁, e₂ ∈ E` in a dyad's common observation kernel (`π_A(e₁) = π_A(e₂) ∧ π_B(e₁) = π_B(e₂)`), if `stepE` preserves that kernel under identical joint actions, then for **all `t : ℕ`**, both agents' internal states and observations remain identically equal under `e₁` and `e₂`. Mutual interaction alone cannot break a shared un-probed blind spot.
   - **Cloned-Chart Invariance (`cloned_third_chart_preserves_dyadic_blind_spot`):** Any third chart `π_C` factoring through `(π_A, π_B)` remains identically blind for all `t : ℕ` — echoing clones cannot break co-drift.
   - **Exactly Two Closure Mechanisms:**
     1. *Independent Third Chart (`independent_third_chart_breaks_dyadic_blind_spot`):* Any chart `π_C` with `π_C(e₁) ≠ π_C(e₂)` admits a separating classifier while all dyadic classifiers collapse — the formal handoff to Chapter 9 (Federations / multi-chart sheaf gluing).
     2. *World Forcing (`world_forcing_breaks_dyadic_blind_spot_in_one_step`):* If environment dynamics violate kernel preservation under `(act_A s_A0, act_B s_B0)`, at least one agent of the dyad strictly receives distinct observations at `t = 1` without needing a third agent.
2. **Boundary Provenance Typology (`B1C8-C32` + Relocated Ch 7 §7.11 Deception):**
   Extending Chapter 7's single-agent Provenance Opacity across the interaction boundary `E` yields four purely structural coupling classes:
   - **Feedback-coupled agent:** Internal state feedback adapts boundary emissions under off-equilibrium load.
   - **Open-loop / Hollow mimic:** Matches feedback emissions on a routine slice `E_rest ⊆ E` without internal state-feedback adaptation.
   - **Non-agent environment:** Perturbs cost/visibility on `E` without an internal evaluative model `V_B`.
   - **`V`-corrupting (deceptive) coupling** *(relocated cleanly from Chapter 7 §7.11 — neutral firewalled dual-stream physics stays in Chapter 7, while observer-requiring `V`-corruption lives here)*: `A` emits a boundary perturbation matching baseline surface presentation while strictly degrading `B`'s post-update representation fidelity.
3. **Proved Boundary Opacity & `V`-Corruption Laws (`Book1CoupledAgentsModern.lean`):**
   - **Routine-Slice Indistinguishability (`boundary_hollowness_indistinguishable_on_routine_slice`):** By induction on `t : ℕ`, along any probe schedule staying within `E_rest`, agent `A` receives the identical boundary observation transcript and reaches the identical internal state against a feedback-coupled counterparty and a Hollow mimic.
   - **Off-Equilibrium Probe Necessity (`hollow_detection_requires_off_equilibrium_probe`):** Distinguishing feedback-coupled from Hollow within horizon `t` strictly requires at least one step `k < t` with `seq k ∉ E_rest`.
   - **Off-Equilibrium Separation (`off_equilibrium_probe_separates_feedback_from_hollow`):** Any off-equilibrium probe where feedback output diverges from surface mimicry yields a 1-step separating test while all `E_rest`-restricted classifiers collapse.
   - **Surface-Invisible `V`-Corruption (`surface_invisible_v_corruption_degrades_representation`):** A boundary perturbation `e_dec` matching baseline `e_base` on the surface map `surf` collapses every surface-only detector while strictly increasing `B`'s post-update representation error `errB (stepB sB e_dec) e_true > errB (stepB sB e_base) e_true`.

---

## §8.5 Coupled-Agent Verification Testbed (`B1C8-C36` — Upgraded Operational)

Because coupling carries no inter-agent substrate (`§8.1`), the open aggregate co-evolution regime (`§8.2`) is directly instantiated by coupling disjoint single-agent instances strictly through a shared physical environment `E` with **zero engineered relational primitives**. RELIC 2.0 upgrades RELIC 1.0's forward-looking proposal to a live operational verification suite (`PHYSIS` coupled agents in `CommonsWorld` / `EmbodiedCommonsWorld` — `RC-1` through `RC-6`, `EMB-1` through `EMB-4`), empirically witnessing scar asymmetry (`RC-1`), channel-severance collinearity mirage (`RC-2`), lag-1 observational empathy (`RC-3b`), absorbing-floor non-recovery (`RC-4` / `EMB-1`), multi-peer smearing & decorrelation (`RC-6`), and zero-init referent nucleation (`RC-Lens` Cell 7).

---

## Complete `B1.C8` Claim Ledger (`36/36`)

| Claim ID | Legacy Topic (RELIC 1.0 Book 1 archival baseline) | RELIC 2.0 Disposition | Target / Formal Anchor |
| :--- | :--- | :--- | :--- |
| `B1C8-C01` | RC as intentionality specialized to agent-referents (`§8.1`) | `KEEP_AND_TIGHTEN` | Book 1 `§8.1` (renamed *Coupled Agent Dynamics*) |
| `B1C8-C02` | De-reification: no "relationship" object (`§8.1`) | `KEEP_AND_TIGHTEN` | Book 1 `§8.1` |
| `B1C8-C03` | Three-layer stack + *"trust/care"* interpretive gloss (`§8.1`) | `RELOCATE_TO_BOOK2` | Stack row updated in Book 1; human *"trust/care"* gloss → Book 2 |
| `B1C8-C04` | Channel definition: directional, domain-specific, local region of `S_A` (`§8.2`) | `KEEP_AND_TIGHTEN` | Book 1 `§8.1` + `§8.2` (`RC-Lens` Cell 7, `RC-6`, `FD3`) |
| `B1C8-C05` | Four properties of agent-referent typing (`§8.2`) | `KEEP_AND_PROVE` | Book 1 `§8.1` + `§8.4` (`Book1CoupledAgentsModern.lean`) |
| `B1C8-C06` | Locality (`RC1`) & asymmetry (`RC1a`) from `S_A ∩ S_B = ∅` (`§8.2`) | `KEEP` | Book 1 `§8.1` |
| `B1C8-C07` | Per-step reduction vs. open aggregate co-evolution regime (`§8.2`) | `KEEP_AND_TIGHTEN` | Book 1 `§8.2` |
| `B1C8-C08` | Channel `V/C/M/S` frame; operational `V` on `EDC_ont\|_σ` (`§8.2`) | `KEEP_AND_PROVE` | Book 1 `§8.2` (`RelationalCalculusModern.lean` smearing/decorrelation) |
| `B1C8-C09` | Relational Network `L = ∪ L_{A_i → A_j}` as analytical union (`§8.2`) | `KEEP` | Book 1 `§8.1` |
| `B1C8-C10` | Four operational consequences of Channel Locality (`§8.2`) | `KEEP` | Book 1 `§8.1` |
| `B1C8-C11` | 16-Channel human interpersonal taxonomy (`§8.3`) | `RELOCATE_TO_BOOK2` | Book 2 (Relational Phenomenology) |
| `B1C8-C12` | 5 human-named Structural Channels & `RA4/RA5` longevity premise (`§8.3`) | `RELOCATE_TO_BOOK2` | Book 2 (2-line invariant viability corollary kept in Book 1 `§8.2`) |
| `B1C8-C13` | Expendable vs. structural human channel framing (`§8.3`) | `RELOCATE_TO_BOOK2` | Book 2 |
| `B1C8-C14` | 4 Channel Clusters (*Stability, Repair, Witness, Orientation*) (`§8.3`) | `RELOCATE_TO_BOOK2` | Book 2 |
| `B1C8-C15` | 5 Instinctual Channels (*Proximity, Duration, Frequency, Synchrony, Offer/Return*) (`§8.3`) | `RELOCATE_TO_BOOK2` | Book 2 (ethology / attachment phenomenology) |
| `B1C8-C16` | Six Core Channel Properties (`§8.4`) | `RELOCATE_TO_BOOK2` | Book 2 (4 of 6 already Ch 3 transition-map axes) |
| `B1C8-C17` | `V↓C` coupling on tracking regions (`§8.4`) | `KEEP` | Book 1 `§8.2` |
| `B1C8-C18` | Interpersonal channel formation conditions (`§8.4`) | `RELOCATE_TO_BOOK2` | Book 2 |
| `B1C8-C19` | Interpersonal channel deformation conditions (`§8.4`) | `RELOCATE_TO_BOOK2` | Book 2 |
| `B1C8-C20` | Per-step Channel Update Interface `+(ΔV, ΔC, ΔM, ΔS)` (`§8.4`) | `KEEP_AND_TIGHTEN` | Book 1 `§8.2` (`RelationalCalculusModern.lean` lag-1, fragility/scar); domain routing → Book 2 |
| `B1C8-C21` | Alignment as vectorial, relational, dynamic trajectory property (`§8.5`) | `KEEP_AND_TIGHTEN` | Book 1 `§8.3` |
| `B1C8-C22` | `A_align = 1 − angle/π` formula (`§8.5`) | `REPAIR_AND_PROVE` | Book 1 `§8.3` (Dual Objective Alignment, `RelationalCalculusModern.lean`) |
| `B1C8-C23` | Disjoint Manifold Problem: Subjective vs. Objective frames (`§8.5`) | `KEEP_AND_PROVE` | Book 1 `§8.3` (`deconjugate_permVec`, conjugation invariance) |
| `B1C8-C24` | Metric `g` inheritance + Open Item `D1` (`§8.5`) | `REPAIR_AND_CLOSE` | Book 1 `§8.3` (`D1` closed via shared ecological flux space `E`) |
| `B1C8-C25` | Structural directionality (`R_{A→B} ≠ R_{B→A}`, `-∇Φ`, optional `D_ψ`) (`§8.5`) | `KEEP` | Book 1 `§8.3` |
| `B1C8-C26` | Operational `Motion` typing (`§8.5`) | `REPAIR` | Book 1 `§8.3` (well-typed ecological flux `f ∈ ℝ^d` + cross-viability) |
| `B1C8-C27` | 3-Way Misalignment Decomposition (`§8.5`) | `KEEP_AND_PROVE` | Book 1 `§8.3` (`three_way_misalignment_l1_bound`, `three_way_misalignment_independent_regimes`) |
| `B1C8-C28` | Alignment behavioral implications & `V/C/M/S` integration (`§8.5`) | `KEEP_AND_TIGHTEN` | Book 1 `§8.3` (math corollaries kept; *"care-bearing move"* → Book 2) |
| `B1C8-C29` | Fiction/romance-trope table + Care Intrusion (`§8.6`) | `RELOCATE_TO_BOOK2` | Book 2 (narrative/care phenomenology) |
| `B1C8-C30` | Symmetric Cost-Bearing in Resolution (`§8.6`) | `RELOCATE_TO_BOOK2` | Book 2 (bounded by Book 1 `§8.2` no-reset scar/floor laws) |
| `B1C8-C31` | Four Environmental Structure Types (`§8.7`) | `RELOCATE_TO_BOOK3_OR_4` | Book 3/4 (Firewalls/Inhibition already Ch 5/Ch 7 single-agent physics) |
| `B1C8-C32` | Trust Typology: Network-Bearing vs. Hollow vs. Environmental vs. Viral (`§8.7`) | `KEEP_AND_PROVE` | Book 1 `§8.4` (`Book1CoupledAgentsModern.lean` + relocated Ch 7 §7.11 `V`-corruption) |
| `B1C8-C33` | Conflict Geometry maxim & 5 Attack Types (`§8.8`) | `RELOCATE_TO_BOOK3_OR_4` | Book 3/4 (applied adversarial strategy) |
| `B1C8-C34` | Human-channel Survival Criteria (`§8.8`) | `RELOCATE_TO_BOOK3_OR_4` | Book 3/4 (invariant viability kernel already in Book 1 `§8.2`) |
| `B1C8-C35` | Strategic Implications (`§8.8`) | `RELOCATE_TO_BOOK3_OR_4` | Book 3/4 |
| `B1C8-C36` | Coupled-Agent Relational Testbed (`§8.9`) | `UPGRADE_OPERATIONAL` | Book 1 `§8.5` (`PHYSIS` `CommonsWorld` / `EmbodiedCommonsWorld`) |


---

## One-Law Uniform-Substrate Cross-Reference (v2.3)

Cross-referencing Chapter 9 (*Coupled Agent Dynamics*, legacy `B1.C8`) against the Pure One-Law Uniform Dynamical Substrate establishes the cross-scale clone-collapse law, the fan-out conservation vs. read-disturb duality, and shared-submanifold visual re-afference (`0 sorry`, `[Classical.choice, Quot.sound, propext]`):

1. **Cross-Scale Clone-Collapse Identity & Equivariant 2-Design Resolution (`TopologicalOrganismRev3Laws.lean`, `OneLawCausalEmergenceAndReadout.lean`):** Multi-agent `cloned_third_chart_preserves_dyadic_blind_spot` is the exact macro counterpart of single-system **clone-column collapse** (`ol4_clonedColumns_collapse_allTime`: stamping identical internal columns over shared inputs collapses all copies onto a bit-identical trajectory for all time, matching passive synchronized-orbit rank collapse `r35_synchronized_orbit_passive_confounding_converse`). Resolving clone collapse while preserving global permutation fairness (`0` innate bias) requires **equivariant combinatorial block designs** internally (`theia_blockIncidence_injective_breaksAllClones`, `theia_blockIncidence_twoDesign_universalPairCoincidence`) and an **independent, non-cloned third chart** across coupled agents (`independent_third_chart_breaks_dyadic_blind_spot`).
2. **Fan-Out Conservation vs. Read-Disturb Duality (`TopologicalOrganismRev3Laws.lean`, `OneLawPlinkoResultantAndPositiveCone.lean`, `OneLawSteeringFoundations.lean`):** Purely directed one-way broadcast (`m_back = 0`) leaves the sender's trajectory invariant (`ol2_unrestrictedFanOut_zeroSenderBackloading`, `ol2_unrestrictedFanOut_trajectoryInvariance`, confining `bystander_superposition_credit_smearing` to shared/reciprocal buses), yet leaves upstream hubs completely blind to extinguished downstream branches (`plinko_reciprocalBackload_loadShedding_gainBoost`, `PL11`). Wiring linear reciprocal denominator back-loads (`m_back > 0`) restores load-shedding gain relief (`r1_reciprocal_backload_exact_gain_relief`) at the price of destructive read-disturb erasure whenever cumulative active reader load crosses $\sum_k B_k \ge 6/11$ (`r3_conserved_fanout_gluing_basin_preservation`); **quadratic reciprocal back-loading** (`r1_read_disturb_phase_boundary_and_quadratic_expansion`) unifies both by preserving load-shedding relief while expanding safe non-destructive readout to $\sqrt{6/11} \approx 0.7385$.
3. **Shared-Submanifold Visual Re-Afference & Orbit-Balanced Symmetry (`OneLawPreflightAndNurseryLaws.lean`):** Rendering observable effector states onto a non-occluding sub-manifold of $\pi(E_{\mathrm{ont}}|_{\sigma})$ with pre-step boundary-clock alignment places external peer observation (`R_{A\to B}`) and self-generated visual-motor re-afference (`vec_self_proj`, Ch 6) onto the identical Hop-0 receptor coordinates (`0` homunculus coordinate translator), physically realizing `lag0_self_cancellation_vs_lag1_transfer` and enabling pure covert-prediction vicarious transfer. Across trials, contingency-permuted task orbits annihilate history-blind innate reflexes (`theia_orbitBalancedNursery_annihilatesInnateReflex_selectsPlasticity`), acting as the multi-trial dual of `off_equilibrium_probe_separates_feedback_from_hollow` (non-invasively confirmed in `RP-1` archived internal reverse-probe cohort (`RP-1..RP-5`; independently demonstrated synthetically in `examples/reproduce_relic_synthetic_demos.py`), where off-equilibrium lower-bezel indicator zeroing collapses a planted bezel-hollow reflex to `0.0000` active rate / `1.0611` $\ell^1$ shift while graduated observational-transfer cohorts retain `1.0000` covert top-proposal match at `> 180×` to `> 2,300×` smaller shift).
