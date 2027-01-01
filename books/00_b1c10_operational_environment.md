# Book 1, Chapter 10 (`B1.C10`) — The Operational Environment (`RELIC 2.0`)

**Provenance:** Modernized from RELIC 1.0 *Book 1, Chapter 10: EDC and Cross-Layer Fields* (RELIC 1.0 Book 1 archival baseline lines `3970–4515`, `32` claims `B1C10-C01`–`B1C10-C32`).
**Editorial Scope (Book 1 Math Standard):** Book 1 retains strictly the **substrate-neutral operational environment, constraint/maintenance physics, exit-cost inversion, observation-channel mediation, support-preserving gain modulation, and two-timescale causal coupling**. Emotional Affect (*hope/hopelessness/hormones*), Disney Imagineering *"Show"* (*lighting/signage/uniforms/ritual*), literary Genres (*Tragedy, Comedy, Heroic Quest, Slice-of-Life, enemies-to-lovers*), speculative cross-scale analogies (*abiogenesis/evolution/social essays*), and normative *"Care vs. Control"* essays are explicitly relocated to Book 2 or Book 3/4 in the claim ledger below — zero silent drops.
**Formal Backing (`0 sorry`, `[propext, Classical.choice, Quot.sound]`, `NO DATA` general-law extent):**
- `Relic.HavingVsReadingModern` (`fossilized_edc_conservation_mediated_shift`, `fossilized_edc_two_cell_relocation_conserves_mass`, `weber_continuous_grazing_ceiling_lt_half`, `weber_continuous_grazing_locks_b_below_quarter`, `weber_bursty_feast_breaks_half_ceiling`).
- `Relic.Book1EDCModern` (`6` theorems: `maintenance_deficit_halts_vs_replenishment_persists`, `forced_proximity_cost_inversion_and_infinite_exit`, `positive_gain_modulation_preserves_support_and_order`, `observation_channel_mediation`, `slice_relative_grounding_independence`, `omega_actuation_modifies_environment_without_learning`).
- `Relic.Book1TopologyMetricModern` (`strictly_dissipative_finite_horizon_extinction`).
- Live embodied receipts: `EMB-1` (`B_halt` Double Lock-In separatrix), `EMB-2` (conserved fossilized spatial terrain `mass_err = 0.0`, `terrain_l1 = 1.0`, successor `W_enc_vis` shift `1.3336` at `0` weight transfer), `STRESS-1` (continuous-grazing Weber sleep-lockout).

---

## §10.1 Operational Ground Truth, Modeled Maps & Shared Interaction Slices (`B1C10-C01`–`C07`)

1. **The Operational Environment (`B1C10-C01`, `C02`, `C03`).** `E_ont` (formerly `EDC_ont`) is the operational constraint field determining which configurations are **reachable, stable, and affordable** at a given scale — **locally exogenous on the fast per-step timescale, slowly co-evolving under aggregate actuation on the slow timescale** (`§10.4`). It is substrate-agnostic, scale-fractal, and operates even prior to agents (`pre-CHIDI`). `E_rep(A)` is agent `A`'s internal model of `E_ont`; divergence `E_rep(A) ≠ E_ont` is global `V`-failure.
2. **Operational Ground Truth & Three-Way Support Partition (`B1C10-C04`, `C05`).** "Ground truth" denotes strictly the **operational collision constraints** at the agent's scale and context — never metaphysical omniscience. Comparing `V_rep` against `E_ont` yields the exact three-way **support-coverage partition**:
   - **Grounded:** `V_rep ∩ E_ont`
   - **Blind Spots:** `E_ont \ V_rep`
   - **Hallucinations:** `V_rep \ E_ont`
   Support coverage (`0` blind spots, `0` hallucinations) is explicitly distinguished from **quantitative calibration accuracy** (matching Chapter 2 `V`-structure vs. `V`-magnitude and Chapter 9 live `FED-3`).
3. **Shared Interaction Slices (`B1C10-C06`, `C07`, `Book1EDCModern.lean`).** Disjoint agents need not share all of `E_ont`; they couple strictly through the interaction-relevant slice `E := E_ont|_σ` (allowing partial overlap across contexts). Because `E_ont|_σ` is an upstream physical/ecological slice into which Chapter 8 maps via conjugation inverses `(σ_A⁻¹, σ_B⁻¹)`, RELIC 1.0's circular `Ch 8 ↔ Ch 10 ↔ Ch 9` projection dependency is cleanly dissolved. By `slice_relative_grounding_independence`, exact correspondence on slice `σ₁` places zero bound on correspondence over any disjoint nonempty slice `σ₂`.

---

## §10.2 Constraint Sources: Exogenous Physics, Fossilized Terrain & Active Enforcement (`B1C10-C08`, `C09`)

At any declared `(agent, time)` frame, operational constraints partition cleanly by source (time-relative source labels, not immutable essences):
1. **Exogenous Physical / Ecological Constraints:** Non-agent-authored conservation laws, thermodynamics, spatial limits, and environmental resource dynamics.
2. **Passive Fossilized Terrain (`M_eval` Sediment):** Agent-authored conserved physical or informational artifacts persisting even when active coordination dissolves (`δ_F = 0`). Formally proved in `HavingVsReadingModern.lean` (`fossilized_edc_conservation_mediated_shift`, `fossilized_edc_two_cell_relocation_conserves_mass`) and witnessed live in `EMB-2` (`mass_err = 0.0`, `terrain_l1 = 1.0`, blind successor `W_enc_vis` shift `1.3336` across disjoint lifespans with `0` weight transfer).
3. **Active Enforcement Loops:** Live Chapter 8/9 coupled agents or Federations executing `δ_F` inside `E` — explicitly separated from passive terrain so active enforcement is never double-counted as static background.

---

## §10.3 Attractor Basins, Signed Maintenance Cost (`C_m`) & Budget Drift (`B1C10-C10`–`C17`)

1. **Basins of Attraction & Non-Gradient Regimes (`B1C10-C10`, `C11`, `C12`).** Following standard dynamical-systems semantics (harmonized with Chapter 3's **attractor / recurrent core** vs. **basin of attraction = pre-image** terminology), a basin is the set of initial configurations flowing to an attractor. Scalar Lyapunov/"height" potentials apply strictly in gradient-dominated regimes; general open dissipative systems (including chiral 3-cycles from Chapters 2–3) also admit non-gradient limit-cycle attractors characterized by basin pre-images and maintenance rate `C_m`. Wider basins signify broader perturbation robustness, not global optimality; iterated selection favors lower-maintenance, higher-robustness attractors.
2. **Signed Maintenance Cost (`B1C10-C13`, `C14`, `C15`).** Effective-complexity drift (distinct from literal thermodynamic entropy) is governed by the derived windowed maintenance rate
   `C_m(s, Δt) = Σ_e C(e) / Δt`
   over a declared maintenance-event partition (derived directly from Chapter 2 signed `C`, introducing zero new primitives):
   - `C_m > 0`: requires net external replenishment to persist;
   - `C_m = 0`: locally maintenance-neutral;
   - `C_m < 0`: locally net-generative (strictly requiring a higher-scale replenishing substrate, never globally resource-free).
3. **Maintenance Deficit Finite-Horizon Halt vs. Viability (`B1C10-C16`, `C17`, `Book1EDCModern.lean`).** `maintenance_deficit_halts_vs_replenishment_persists` proves that whenever replenishment rate `r_in < C_m`, repeated windows drive any finite initial budget `B_0 ≥ B_halt` strictly below `B_halt` in finite time (paired with `strictly_dissipative_finite_horizon_extinction`, `weber_continuous_grazing_locks_b_below_quarter`, and live `STRESS-1` / `EMB-1`), producing partial collapse, full collapse, or phase transition; conversely `r_in ≥ C_m` (or `C_m ≤ 0` with `r_in ≥ 0`) maintains `B(t) ≥ B_halt` for all `t : ℕ`. Stabilization splits cleanly into three dynamical regimes: active replenishment (`r_in ≥ C_m`), passive low-`C_m` rigidity, and locally self-sustaining (`C_m ≤ 0`).

---

## §10.4 Exit-Cost Inversion, Observation Mediation, Gain Modulation & Two-Timescale Coupling (`B1C10-C18`–`C32`)

1. **Downward Constraints & Forced Proximity Cost Inversion (`B1C10-C18`, `C19`, `C20`, `C21`, `Book1EDCModern.lean`).**
   - `E_ont` immediately constrains baseline costs, risk surfaces, observability, and coupling/Federation feasibility (`C18`).
   - **Forced Proximity (`C19–C21`):** A region-level constraint bundle `(V_floor ∈ [0, 1], Interaction_rate ∈ ℝ⁺, Separation_cost ∈ WithTop ℝ, Resolution_pressure ∈ ℝ⁺)` (distinguishing accumulating unresolved load from driving demand `S`). `forced_proximity_cost_inversion_and_infinite_exit` proves over `WithTop ℝ` that raising `C_exit` strictly above finite reconfiguration cost `C_reconf` inverts minimum-cost selection from exit to internal reconfiguration (or rupture when budget `< C_reconf`), and setting `C_exit = ⊤` eliminates exit under every finite budget `B : ℝ`. Cost inversion guarantees neither consent nor beneficial repair, and involuntary dyadic compatibility does not by itself instantiate Chapter 9 Federation entity closure.
2. **Observation-Channel Mediation (`B1C10-C27` Math Kernel, `Book1EDCModern.lean`).** Because agents never read `E_ont` directly, `observation_channel_mediation` proves that every update mediated through sensory map `π : E → O` collapses identically on kernel pairs `π e₁ = π e₂`, while distinct percepts admit a separating test. Any systematic `E_ont → E_rep(A)` coupling must pass through `π`. *(Applied environmental cue design / Imagineering "Show" is relocated to Book 2 / Book 4.)*
3. **Support-Preserving Positive Gain Modulation (`B1C10-C25`, `C26` Math Kernel, `Book1EDCModern.lean`).** `positive_gain_modulation_preserves_support_and_order` proves that scaling route costs by any strictly positive modulation field `a > 0` (`scaleWithTop a`) preserves exact reachability support (`c x ≠ ⊤`) and strict route ordering (`c x < c y`) without creating or destroying topological regions (`no-new-territory` law), while permitting state-dependent inertia and hysteresis. *(Emotional Affect and literary Genre priors are relocated to Book 2 / Book 4; mathematically, a slow context prior adding zero dimensions is simply a metastable context state / shunting gate from Chapters 4–7.)*
4. **Two-Timescale Causal Coupling & `Ω`-Actuation Repair (`B1C10-C22`, `C23`, `C31`, `Book1EDCModern.lean` — Repairing `B1C10-B10`):**
   - Bidirectional agent–environment coupling is non-circular by discrete causal time-scale separation (`twoTimescaleTraj`: fast downward read of `e_t`, lagged upward update `e_{t+1}`).
   - **Repairing RELIC 1.0's `Ω`-exclusion bug (`line 4309`):** `omega_actuation_modifies_environment_without_learning` proves that an agent with completely frozen internal state (`∀ t, s_t = s_0`, zero `R`-path learning) can still strictly modify `E_ont` in `1` step (`e_1 ≠ e_0`). Upward influence therefore splits cleanly into two channels:
     1. **Direct Physical Actuation (`ΔE_phys`):** *Both* `R`- and `Ω`-activity modify `E_ont` whenever motor actions act on the shared physical substrate.
     2. **Reflective Institutional Sedimentation (`G_R(t, Δ) = Σ_i τ_i · δM_i`):** Specifically tracks `R`-gated evaluative learning and norm deposition into passive institutional terrain (bounded by routed member visibility).
5. **Sustained Structured Agency Capstone (`B1C10-C32`).** Aligned with Chapter 4's agent ladder (`Minimal → Constructive → Embodied`), sustained structured agency at the environmental scale is the operational capacity to maintain a `V`-grounded, `C_m > 0` structured configuration via replenishment `r_in ≥ C_m` against dissipative drift toward `B_halt`.

---

## Complete `B1.C10` Claim Ledger (`32/32`)

| Claim ID | Legacy Topic (RELIC 1.0 Book 1 archival baseline) | RELIC 2.0 Disposition | Target / Formal Anchor |
| :--- | :--- | :--- | :--- |
| `B1C10-C01` | Minimal definition of operational constraint field (`§10.1`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.1` (renamed *The Operational Environment*; two-timescale exogenous qualifier) |
| `B1C10-C02` | Substrate-agnostic, scale-fractal, pre-CHIDI scope (`§10.1`) | `KEEP` | Book 1 `§10.1` |
| `B1C10-C03` | `E_ont` vs. `E_rep(A)` global `V`-failure (`§10.1`) | `KEEP` | Book 1 `§10.1` |
| `B1C10-C04` | Operational ground truth (collision constraint, not omniscience) (`§10.1`) | `KEEP` | Book 1 `§10.1` |
| `B1C10-C05` | Three-way `V` partition: Grounded / Blind Spots / Hallucinations (`§10.1`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.1` (support coverage separated from calibration accuracy) |
| `B1C10-C06` | Shared interaction slice `E := E_ont\|_σ` (`§10.1`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.1` (dissolves circular `Ch 8 ↔ Ch 10` dependency via Ch 8 deconjugation) |
| `B1C10-C07` | Context-relative partial slice overlap (`§10.1`) | `KEEP_AND_PROVE` | Book 1 `§10.1` (`slice_relative_grounding_independence`) |
| `B1C10-C08` | Time/agent-relative constraint source partition (`§10.2`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.2` (sharpened to Exogenous Physics / Passive Terrain / Active Enforcement) |
| `B1C10-C09` | Passive fossilized terrain vs. active Federation enforcement (`§10.2`) | `KEEP_AND_PROVE` | Book 1 `§10.2` (`fossilized_edc_conservation_mediated_shift`, `fossilized_edc_two_cell_relocation_conserves_mass`, live `EMB-2`) |
| `B1C10-C10` | Basin of attraction = attractor pre-image (`§10.3`) | `KEEP` | Book 1 `§10.3` (harmonized with Ch 3 terminology) |
| `B1C10-C11` | Configuration basins & wider-basin robustness vs. optimality (`§10.3`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.3` (generalized past scalar height to non-gradient chiral attractors) |
| `B1C10-C12` | Iterated pattern selection for lower-maintenance stability (`§10.3`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.3` (normative care/control gloss trimmed) |
| `B1C10-C13` | Effective-complexity drift (distinct from thermodynamic entropy) (`§10.4`) | `KEEP` | Book 1 `§10.3` |
| `B1C10-C14` | Derived maintenance rate `C_m(s, Δt) = Σ_e C(e) / Δt` (`§10.4`) | `KEEP` | Book 1 `§10.3` |
| `B1C10-C15` | Signed `C_m` semantics (`> 0`, `= 0`, `< 0` locally generative) (`§10.4`) | `KEEP` | Book 1 `§10.3` |
| `B1C10-C16` | Maintenance deficit (`r_in < C_m`) drives budget to `B_halt` (`§10.4`) | `KEEP_AND_PROVE` | Book 1 `§10.3` (`maintenance_deficit_halts_vs_replenishment_persists`, live `STRESS-1` / `EMB-1`) |
| `B1C10-C17` | Collapse modes & stabilization trichotomy (`§10.4`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.3` (*Care vs. Control* framing → Book 3/4) |
| `B1C10-C18` | Fast downward influence of `E_ont` on agent/coupled dynamics (`§10.5`) | `KEEP` | Book 1 `§10.4` |
| `B1C10-C19` | Forced Proximity typed constraint bundle (`C_exit ∈ WithTop ℝ`) (`§10.5`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.4` (`S_mag` accumulation slip fixed; scenarios stripped) |
| `B1C10-C20` | Forced Proximity cost inversion (`C_sep ≥ C_reconf` / `⊤`) (`§10.5`) | `KEEP_AND_PROVE` | Book 1 `§10.4` (`forced_proximity_cost_inversion_and_infinite_exit`) |
| `B1C10-C21` | Involuntary dyadic compatibility ≠ Federation entity closure (`§10.5`) | `KEEP` | Book 1 `§10.4` |
| `B1C10-C22` | Slow upward feedback reshaping passive terrain (`§10.5`) | `REPAIR_AND_PROVE` | Book 1 `§10.4` (split into direct `R + Ω` physical actuation + `R`-gated sedimentation) |
| `B1C10-C23` | Upward aggregation `G_R(t, Δ)` & `Ω`-actuation correction (`§10.5`) | `REPAIR_AND_PROVE` | Book 1 `§10.4` (`omega_actuation_modifies_environment_without_learning`, repairs `B1C10-B10`) |
| `B1C10-C24` | Speculative cross-scale extensions: abiogenesis, evolution, culture (`§10.6`) | `RELOCATE_TO_BOOK4_OR_EPILOGUE` | Book 4 / Epilogue |
| `B1C10-C25` | Emotional Affect vs. support-preserving gain modulation (`§10.7`) | `SPLIT_KEEP_MATH_RELOCATE_PHENOMENOLOGY` | `positive_gain_modulation_preserves_support_and_order` in Book 1 `§10.4`; emotional Affect → Book 2 |
| `B1C10-C26` | Affect inertia, hysteresis & learned emotional defaults (`§10.7`) | `RELOCATE_TO_BOOK2` | Book 2 (state-dependent modulation hysteresis noted in Book 1 `§10.4`) |
| `B1C10-C27` | Imagineering *"Show"* vs. observation-channel mediation (`§10.8`) | `SPLIT_KEEP_MATH_RELOCATE_DESIGN` | `observation_channel_mediation` in Book 1 `§10.4`; *"Show"* / cue design → Book 2 / Book 4 |
| `B1C10-C28` | Literary Genre as macro expectation prior (`§10.9`) | `RELOCATE_TO_BOOK2_OR_4` | Book 2 / Book 4 (1-line reduction to metastable context state in Book 1 `§10.4`) |
| `B1C10-C29` | Genre vs. Affect distinction & Genre presets (`§10.9`) | `RELOCATE_TO_BOOK2_OR_4` | Book 2 / Book 4 |
| `B1C10-C30` | Bidirectional Affect/Genre cross-layer couplings (`§10.10`) | `RELOCATE_TO_BOOK2_OR_4` | Book 2 / Book 4 |
| `B1C10-C31` | Fast-down / slow-up two-timescale causal coupling discipline (`§10.10`) | `KEEP_AND_PROVE` | Book 1 `§10.4` (`twoTimescaleTraj` non-circularity) |
| `B1C10-C32` | Sustained structured agency against effective-complexity drift (`Summary`) | `KEEP_AND_TIGHTEN` | Book 1 `§10.4` (aligned with Ch 4 agent ladder) |


---

## One-Law Uniform-Substrate Cross-Reference (v2.3)

Cross-referencing Chapter 8 (*The Operational Environment*, legacy `B1.C10`) against the Pure One-Law Uniform Dynamical Substrate anchors the living boundary, passive biochemical/electrical equivalences, transition-work vs. standing-power split, and fossilized terrain duality (`0 sorry`, `[Classical.choice, Quot.sound, propext]`):

1. **Memoryless Hop-0 Living Boundary, Mass-Action CRN & Passive Kirchhoff Equivalences (`TopologicalOrganismRev3Laws.lean`, `TopologicalOrganismRev4Laws.lean`, `OneLawSteeringFoundationsPart5.lean`, `OneLawSteeringFoundationsPart9.lean`):** External sensory flux enters through pure-shunt Hop-0 receptors guaranteeing **1-tick exact dark rest** and exact **Naka–Rushton / Weber `100×` glare compression** (`sb2_sensoryReceptor_oneTickDarkRest`, `sb2_sensoryReceptor_nakaRushton_weberCompression`), while valuation incidence enforces closed-cycle zero-arbitrage across every unnourished trajectory (`ol5_zeroArbitrage_closedCycle_nonpos`, `hp3_ceaApp_excluded_zeroArbitrage_allTrajectories`, `hp8_inferiorOlive_errorContraction_and_zeroRpeLeak`). On pure positive-cone hypergraphs ($s_e \in \{0, +1\}$), `ol1Target` is simultaneously the exact quasi-steady-state catalytic enzyme fraction of a conserved competitive-inhibition mass-action network (`r23_positive_cone_ol1_exact_mass_action_qss_equivalence`, directly proving arbitrary-spectral-radius global `[0, 1)^N` stability `r27_arbitrary_spectral_radius_global_positive_cone_contraction`) and the unique steady-state Kirchhoff node voltage of a passive `[0V, +1V]` divider (`r36_passive_kirchhoff_divider_exact_ol1Target_equivalence`), as well as (`OneLawSteeringFoundationsPart12.lean` `R49`) the exact Holling Type-II (`k = 1`) and Type-III (`k = 2, 3` low-density prey-refuge) functional responses (`r49_one_law_exact_holling_type2_type3_functional_response_isomorphism`, `r49_holling_type2_vs_type3_low_density_prey_refuge_dichotomy`), where `Order-3` keystone predator-switching sustains rare-species invasion permanence against Gause competitive exclusion (`r49_k2_unpartitioned_gause_competitive_exclusion_quadratic_dominance`, `r49_order3_keystone_predator_switching_invasion_permanence_and_cap`) while non-selective over-harvesting shunts $m \le a + H$ force global extinction (`r49_overharvesting_shunt_global_extinction_threshold`).
2. **Exact Maintenance Expenditure Split (`PL10a–c`, `R36_03–04`) & Voluntary Observation Shuttering:** Combining `maintenance_deficit_halts_vs_replenishment_persists` with `OneLawPlinkoResultantAndPositiveCone.lean` and `OneLawSteeringFoundationsPart9.lean` splits operational maintenance `C_m` into **(a) basal somatic upkeep**, **(b) zero ongoing state-transition work on settled worn terrain** (`plinko_wornTerrain_equilibrium_zeroTransitionWork`) and **exact `0.0 W` Thomson dark-standby power under pure-denominator shunting** (`r36_thomson_minimum_joule_heat_and_zero_dark_power_identity`), **(c) `2M` continuous burn / $2 g m p > 0$ shoot-through standing Watts under antagonistic or signed countervailing opposition** (`r36_signed_balanced_pair_standing_joule_burn_vs_zero_power_shunt`), and **(d) strictly positive mechanical transition work for active pulses, indecisive oscillation, carving, sleep washout (`plinko_terrainModification_and_sleepWashout_noFreeReset`), and tipping holding states**. Voluntary visual shuttering during paused-world sleep (keeping interoceptive pain/arousal channels live so Dawn Arousal exits sleep cleanly) directly instantiates `observation_channel_mediation`.
3. **Fossilized Terrain = Inter-Agent Horizontal Holding Bridge:** Passive conserved environmental terrain (`fossilized_edc_conservation_mediated_shift`, persisting at `δ_F = 0` after actor exit) is the exact inter-agent dual of Chapter 7's internal zero-work horizontal holding bridge (`plinko_threeChart_disjointPulse_resultantLocus`), stitching temporally disjoint actor trajectories through a shared persistent state.
