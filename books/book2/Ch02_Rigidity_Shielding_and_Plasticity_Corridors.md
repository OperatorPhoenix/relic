# RELIC 2.0 — Book 2, Chapter 2: Local Degree Rigidity, External-Force Shielding, and the Plasticity Viability Corridor

> **Status:** RELIC 2.0 Modernized Canon v2.3 (100% substrate-agnostic main spine).
> **Upstream Dependencies:** [Book 1 Unified Spec](../BOOK1_UNIFIED_SPEC.md) (`Ch 2, Ch 4–6`), [Book 5 Unified Spec v2.3](../book5/BOOK5_UNIFIED_SPEC.md) (`§3.4, §5.3–5.4, §6.4`), `Arche / Theia {MemoryRigidityLaws, CurvatureRevisionLaws, BalancedInhibitionLaws, OneLawCausalEmergenceAndReadout, OneLawPreflightAndNurseryLaws, OneLawPlinkoResultantAndPositiveCone, OneLawChartGrowthAndStabilization, OneLawSteeringFoundations, OneLawSteeringFoundationsPart2, OneLawSteeringFoundationsPart5, OneLawSteeringFoundationsPart6, ShuntingAtlasLaws, TopologicalOrganismRev4Laws, SimplicialTopologyLaws}`, `Relic.RelicOneLawBridgeModern`.
> **Legacy Lineage:** Replaces uncalibrated legacy rigidity, tolerance-window, and reconsolidation prose (`Ch 2 §2.6`, `App A §G.2–G.4`) with exact One-Law degree-rigidity thresholds, external-force shielding, the two-sided plasticity corridor, the `12×` pruning window, and mandatory two-phase quadrature sleep.

---

## 2.1 The Plasticity-Stability Dilemma as Exact Phase Geometry

Any history-bearing dynamical system must simultaneously **retain** acquired structure across silent intervals and **revise** that structure when operational reality (`E_ont`) changes. Book 1 established the microscopic mechanisms of no-reset memory (`Ch 5`) and divisive normalization (`Ch 2, Ch 6`). This chapter derives the exact macroscopic dynamical boundaries that bracket lifelong adaptability:

1. **Lower Boundary (Calcification):** Excessive local coupling degree locks consolidated attractors permanently against all external evidence, regardless of amplitude.
2. **Upper Boundary (Blanket Latch Flood):** Indiscriminate over-plasticity saturates competing holding states simultaneously, collapsing post-shunt differential choice contrast identically to `0`.
3. **Offline Maintenance Constraint:** Preserving consolidated prior structure while pruning fragile surface noise across an unbroken lifetime mathematically forbids single-phase static sleep and forces **two-phase orthogonal quadrature**.

---

## 2.2 Local Degree Calcification (`K_16 / K_17 / K_18`) vs. Scale-Invariant Bounded Degree (`C_n(1..6)`)

Under uniform divisive triadic dynamics (`g = 11/32, g_L = 1/2`), pairwise relational links consolidated inside triangular consistency loops (`plaquetteField_independent_of_ownLink`) act during silence as an iterative soft majority-logic decoder (`flippedConfig_fieldSign_iff_minorityBroken`): isolated errors revert to the consistent triangle majority, while coherent relabelings exceeding half of a coordinate's incident links flip cleanly. Paired with neutral energy-arousal and familiarity-inhibition gates `(G, I)`, recall is self-terminating and strictly non-inverting (`energyArousal_gateDifference_identity`, `energyArousal_gateNeverInverts`), clearing small activity cubically back to exact dark rest.

Yet scaling the interaction graph reveals a sharp structural law: **calcification is governed by local triangle degree `k`, never by total system size `N`**.

### 2.2.1 Three Exact Freeze Thresholds on All-to-All Graphs (`K_n`)

On a complete graph `K_n`, relabeling a single boundary coordinate forces `n - 1` incident links to flip simultaneously, each opposed by `k = n - 2` consolidated triangles (`MemoryRigidityLaws.lean`; exact `2^24` fixed-point verification in `Book 5 Unified Spec §3.4`):

| Graph Family | Size `n` | Triangles per Link (`k`) | Consolidated Link `h*` | 1D Scalar Barrier `w_crit` | Dynamical Revisability Regime |
| :--- | ---: | ---: | ---: | ---: | :--- |
| Complete `K_n` | `8` | `6` | `0.5870` | `0.2377` | Directly revisable (low external drive) |
| Complete `K_n` | `15` | `13` | `0.8716` | `1.5352` | Directly revisable (episodic & continuous clamp) |
| Complete `K_n` | **`16`** | **`14`** | `0.8822` | `1.7087` | **Episodic duty-cycle freeze:** inter-episode silent pause resets arousal and snaps recall back (`max_w = 1.7040 < w_crit`), freezing under episodic scenes even at amplitude `65,536`, while an unbroken continuous clamp still tunnels through (`1,286` steps). |
| Complete `K_n` | **`17`** | **`15`** | `0.8912` | `1.8819` | **Unbroken-clamp coupled freeze:** permanently locked (`H_01* = +0.5258 > 0`) even under an infinite continuous clamp because (i) contradicted links cancel inside signed familiarity (`F_s < F_a`), throttling the write gate (`1.7100 < 2`), and (ii) unchanged background links stiffen the opposing bulk (`0.8912 -> 0.9019`, lifting effective `w_crit` to `1.9093`). |
| Complete `K_n` | **`>= 18`** | **`>= 16`** | `>= 0.8989` | **`>= 2.0548`** | **Uncoupled 1D ceiling freeze:** restoring fixed point exists above the theoretical maximum write ceiling `w <= 2` (`collectiveRelabel_noRestoringFixedPoint`, `collectiveRelabel_restoringFixedPoint`, `noveltyWriteGate_lt_inverseDegree`). |
| **Bounded Ring `C_n(1..6)`** | **`32` to `512`** | **`10..5`** | **`0.7881..0.6574`** | **`1.0104`** *(uniform `k=10` proxy)* | **Size-invariant revisability:** revisable at constant external amplitude across the entire `n = 32..512` ladder while rescuing locally subcritical distance-`6` links (`k = 5`). |

Two architectural consequences follow immediately:
1. **Pause-Induced Entrenchment:** At the critical boundary (`K_16`), inserting even a `1`-step silent gap between contradicting episodes lets consolidated recall snap the coordinate back to its entrenched polarity, turning a tunnelable barrier into a hard episodic freeze.
2. **Bounded Fan-In as a Law of Lifelong Learning:** Scaling total memory capacity without sacrificing revisability requires keeping local triangle degree strictly inside the bounded-degree corridor (`C_n(1..6)` and bounded fan-in `deg_in <= 64`) paired with localized gate blocks so global gate dilution cannot stall dark clearance at large `N`.

---

## 2.3 External-Amplitude Core Shielding vs. Targeted Internal Disinhibition

In a divisive medium where external boundary flux `u_0` enters both numerator and denominator (`f_lin(u, S, D) = (u + g S) / (g_L + |u| + g D)`), **brute external force hits a hard mathematical saturation ceiling**:

- **Bounded Post-Receptor Saturation (`theia_externalAmplitude_monomial_strictlyLtOne`):** For arbitrarily large external amplitude `|u_0| -> ∞`, every post-receptor opposing monomial stays strictly inside `(-1, 1)`.
- **External-Amplitude Core Shielding (`theia_externalAmplitude_coreRigidity_shielding`):** While 1- and 2-triangle holding cores (`m_core ∈ {8, 16}`) remain directly revisable by sustained external contradiction, a 3-triangle coupled deep core (`m_core = 24`) stays permanently locked inside `[1/2, 1)` against **unbounded head-on external force**.
- **Targeted Internal Disinhibition (`theia_internalDisinhibition_shuntOverride_unlocksCore`):** Applying an *internal* pure-denominator shunt `D^0 >= m_core / 4 - g_L / g` (`50/11` for `m_core = 24`) lowers the core's effective gain ratio below its saddle-node threshold and unlocks the deep core cleanly without increasing external force.

Two companion divisive laws and one interaction-order qualification sharpen why head-on force fails and when upstream flanking succeeds:
1. **Supralinear (`k >= 2`) Qualification for Upstream Flanking (`r5_linear_two_hop_shunt_flux_no_free_lunch` vs. `r5_quadratic_two_hop_upstream_amplification_iff`):** Across a purely linear (`k = 1`) relay, upstream shunting always requires *strictly greater* shunt flux than head-on downstream shunting (`X_up = (den_r / g_L) X_down > X_down`). Upstream undercutting beats head-on intervention **if and only if** the relay integrates **supralinearly (`k >= 2`)**, shrinking illegal 1-hop interventions (`Δm = 18 -> 7 <= 8`) with `0.0` protected collateral (`r5_downstream_collateral_cone_invariance`).
2. **Gain-Independent Fan-Out Dilution (`divTarget_gainIndependent_dilution_ceiling`):** Under background load across `d` active couplings, any single branch's post-shunt influence is capped below `1 / (d α)` independently of its gain `g`.
3. **Chiral DC Backlash Rebound (`chiralDCAdaptation_steadyState_and_rebound`):** Applying sustained top-down chiral pressure `u` accumulates conjugate internal tension `g u / (1 + g^2)` that fires an **opposite-sign backlash** `-(g^2 / (1 + g^2)) u` the instant external pressure is removed.

---

## 2.4 The Two-Sided Plasticity Viability Corridor

Lifelong adaptive agency inhabits a strict two-sided corridor between under-plastic rigidity and over-plastic saturation:

### 2.4.1 Lower Wall: Calcification, Static Tonic Catatonia, and Sub-Barrier Traps
- **High-Degree Calcification (`§2.2`) & External Shielding (`§2.3`).**
- **Static Tonic Catatonia (`static_high_tonic_shunting_traps_catatonia` vs. `shunting_tonic_deliberation_finite_exit`):** Static high global shunting prevents any state transition from reaching commitment, trapping the system in catatonic immobility; deliberate exit requires dynamically modulated shunting.
- **Sub-Barrier Ladder Trap (`theia_bistableLadder_belowSaddleBarrier_allTimePrefixTrap`) & Cascaded Exponent Deadzone (`theia_cascadedExponent_deadzoneCliff_vs_matchedIgnition`):** Cascading sub-unit factors beyond matched polynomial degree collapses drive inside the `[-τ, τ]` deadzone, permanently trapping downstream states below their saddle-node barrier.
- **Discrete Integer Granularity Blind Spots & Single-Edge Append-Only Lock-In (`r11_integer_granularity_blind_spot_iff`, `r11_monomial_refinement_stretches_band_width`, `r11_positive_cone_shunt_compensation_reversibility_iff`):** Bounded integer multiplicities `m ∈ {1..8}` create exact unreachable 1-hop target bands (cured without floating-point weights by sub-unit `Order-2` modulator gating stretching band width by `1 / q`), while single-edge saturation at `m_over = 8` creates 1-hop append-only lock-in (`d_comp = 13 > 8`) even at `0` triangle degree — curable only by 2-hop quadratic upstream shunting (`r5_quadratic_two_hop_upstream_amplification_iff`).

### 2.4.2 Upper Wall: Blanket Latch Flood, Zero-Threshold Drift, and Origin Escape
- **Blanket Latch Flood (`theia_blanketLatchFlood_collapses_differentialMargin` vs. `theia_sparseLatch_strictlyPositive_differentialMargin`):** If plasticity recruits `100%` of competing holding states indiscriminately, post-shunt differential choice contrast collapses identically to **`0`** (`y_A - y_B = 0`). Contrast survives if and only if holding-state recruitment remains sparse (`theia_readoutP3_selectiveVeto_and_floodAntiCatatonia_iff`).
- **Unadapted DC Leak (`theia_dcSteadyState_leakIgnition_vs_adaptedSquelch`) & Zero-Threshold Catastrophic Drift (`shunting_zero_threshold_catastrophic_drift` vs. `shunting_nmda_finite_zero_drift_and_breakthrough`):** Without a finite ignition threshold or baseline adaptation, ambient background correlations overwrite stored structure continuously; a finite threshold preserves exact `0` drift in dormant contexts while allowing genuine supra-threshold breakthroughs.
- **Origin `Order-1` Nilpotency & Degree-Matched Inhibition (`theia_blockTriangular_macroSheet_order1Nilpotency`, `theia_order1_twoCycle_originEscape`, `theia_degreeMismatch_cubicMinusQuad_signFlip_iff`):** Keeping all `Order-1` couplings strictly acyclic guarantees finite-step dark clearance (`J(0)^R = 0`), whereas a positive `Order-1` two-cycle escapes the `τ`-deadzone spontaneously. Matching excitatory and inhibitory polynomial degrees prevents sub-threshold polarity-inversion pockets (`+6 x^3 - 4 x^2 < 0` on `0 < x < 2/3`).

### 2.4.3 Dormant Frontier Recruitment as Algebraically Mandatory Escape (`O(T)` vs. `O(1)` Continual Closure)
Inside the viability corridor, sustained novel demand neither calcifies old cores nor floods existing ones: unrecruited reserve territory carries **exact `0` resting activity and `0` metabolic/routing drag** (`chartAtlas_dormantTerritory_exactZero_and_zeroDrag`), activates selectively when local prediction fails (`chartAtlas_overflowRupture_recruitsFrontier_vs_quenchedAsleep`), and arrests deeper recruitment automatically once prediction cancels surprise (`chartAtlas_ringPrediction_cancelsSurprise_arrestsDeeperRings`, `chartAtlas_newbornEasyClumsy_to_adultSculptedPrecision`).

Across $T$ sequential no-reset tasks (`OneLawSteeringFoundationsPart5.lean`), dormant reserve recruitment is not merely convenient — it is **algebraically mandatory**:
- **Fixed `O(1)` Shared-Coordinate Walls:** Any single shared coordinate under fixed-sign append-only plasticity hits an exact **Dale Developmental Closure Horizon** $T_{\max} = (E_{\mathrm{new}}(1 - \theta)/\theta - a)/\Delta D = 317/77 \approx 4.117$ (`r24_continual_append_only_developmental_closure_horizon_iff`), a **Forward Unlearning Failure Horizon** $T_{\mathrm{unlearn}} = 1438/429 \approx 3.352$ (`r24_continual_unlearning_forward_failure_beyond_horizon`), and an exact **Shared-Pool Plasticity–Retention Pareto Loss** (`r24_shared_pool_plasticity_retention_pareto_wall`).
- **2-Hop Disinhibitory Spontaneous Backward Re-Memorization (`r24_shared_shunt_chain_backward_rememorization_iff`):** Even in pure positive-cone networks (`s_e ∈ {0, +1}`, zero subtractive `-M` scars), if a previously suppressed behavior `Task 1` is held quenched by a *shared* inhibitory/shunting coordinator `I`, applying an upstream shunt $d_2 > d_{\mathrm{rebound}} = \frac{d_1 E_I}{R_1} - (a + E_I) = 3218/737 \approx 4.366$ onto `I` during `Task 2` **disinhibits `I` and causes `Task 1` to spontaneously re-memorize**!
- **Disjoint Context-Gated Dormant-Reserve Cure (`r24_disjoint_gated_continual_unlearning_zero_backward_rememorization`, `r24_dormant_reserve_recruitment_preserves_goldilocks_width_all_T`):** Routing sequential tasks onto `O(T)` disjoint context-gated dormant reserves snapped to `0.0` off-context by `shrinkTau` guarantees **bit-exact `0.0` backward re-memorization and $T$-invariant rehabilitation width `39/28` for all $T \in \mathbb{N}$**.

---

## 2.5 Supercritical Consolidation, the `12×` Pruning Window, and Mandatory Two-Phase Quadrature Sleep

Even inside a flat, uniform-rate (`r = 1`), weight-free state array `z ∈ [0, 1)^N`, exact saddle-node mechanics separate transient working traces from consolidated long-term memory and dictate the structure of offline maintenance:

### 2.5.1 Exact Saddle-Node Threshold (`m_crit = 64/11`) and the `12×` Rational Pruning Window
On any dark (`u_i = 0`) `Order-2` cyclic motif under pure-denominator shunt `D^0 >= 0`, setting `L = g_L + g D^0` and `G = g m_eff` yields the exact displacement factorization `y(L + G y^2) - G y^2 = y(G(y - 1/2)^2 + (L - G/4))`:
- **Subcritical Contraction (`theia_order2_asymmetricDark_stepContraction`, `theia_subcriticalEnvelope_finiteTime_zero`):** Whenever `m_eff <= m_crit(D^0) = 4 g_L / g + 4 D^0 = 64/11 + 4 D^0`, every asymmetric state contracts by at least `τ` per step and clears to **exact `0`** in finite steps. Isolated elastic traces (`m = 4` or `m = 5`) self-clear cleanly without polluting long-term structure.
- **Supercritical Bistable Lock (`theia_order2_supercritical_lockIn_step`, `theia_order2_supercritical_allTime_basin`, `theia_canonicalConstants_cooperativeConsolidation_and_sleepPruning`):** Co-igniting motifs whose combined multiplicity exceeds `64/11` (e.g., `m = 6` labile surface state or `m = 4 + 4 = 8` cooperatively consolidated deep core) lock permanently inside `[1/2, 1)` with zero mutable weights.
- **Exact `12×` Rational Pruning Window & Critical Slowing Down at the `6/11` Rim (`plinko_twelveFold_divisiveConsolidation_window`, `r27_saddle_node_critical_slowing_down_bottleneck_velocity`):** The erasure threshold `D^0_erase(m_eff) = m_eff / 4 - 16/11` equals `1/22` for fragile `m = 6` surface states and `6/11` for consolidated `m = 8` cores — an exact **`12 : 1` rational window** `D^0 ∈ (1/22, 6/11)`. Any uniform pure-denominator wave inside `(1/22, 6/11)` automatically extinguishes `m = 6` surface noise to exact `0` while keeping `m = 8` consolidated cores intact; crossing above the upper rim $d_{\mathrm{crit}} = 6/11$ triggers exact bottleneck factorization $z - F(z) = \frac{z(m_s(z - 1/2)^2 + (d_0 - d_{\mathrm{crit}}))}{a + d_0 + m_s z^2}$ with $\Theta(1 / \sqrt{d_0 - 6/11})$ passage-time critical slowing down, while shared-clique pure-denominator competition ($m_{\mathrm{lat}} \ge 2 \implies D^0 \ge 6/11$ on $[1/2, 1)^2$) forbids `GO == NO-GO` co-calcification and actively overwrites superseded holding states (`plinko_sharedClique_noCoCalcification_and_opponentErasure`, `r27_k_well_positive_cone_ring_anti_cocalc_and_capacity`).

### 2.5.2 Impossibility of Single-Phase Sleep and Forced Two-Phase Quadrature
Offline maintenance faces an exact mathematical obstruction (`OneLawCausalEmergenceAndReadout.lean`, `TopologicalOrganismRev4Laws.lean`):
1. **Single-Phase Impossibility (`theia_singlePhaseSleep_deepRevisability_erasesPriorCores`, `theia_singlePhaseSleep_consolidationPruning_impossibility`):** Any single static offline phase whose global shunt is strong enough to prune surface clutter or allow deep revisability across a maintenance horizon **unconditionally erases unrehearsed prior-day consolidated cores** once waking sensory support vanishes (`theia_sleepConsolidation_wakingFactor_identicallyZero`, `theia_wakingPeerShunt_destroysDeepMemoryTriad`).
2. **Mandatory Two-Phase Orthogonal Quadrature (`theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation`, `theia_canonicalSleepQuadrature_f4a`):** Preserving prior consolidated structure while selectively consolidating tagged new structure and pruning untagged surface noise mathematically forces **two non-overlapping offline phases** (`swr_win * trn_down = 0`):
   - *Phase 1 (Zero-Shunt Replay Consolidation):* Promotes tagged surface structure into consolidated `m >= 8` cores while deep shunt is `0`.
   - *Phase 2 (Zero-Write Divisive Downscaling):* Applies a uniform pure-denominator wave inside the `(1/22, 6/11)` window to extinguish untagged `m = 6` surface noise while leaving all `m >= 8` cores bit-identically preserved.
3. **In-Graph Stage Ordering, Motor Atonia, and Zero Free Reset (`hp7_nrem_rem_orderedWaveTaps`, `hp7_continuousTrnAndRem_motorAtonia`, `plinko_terrainModification_and_sleepWashout_noFreeReset`):** Tapping an endogenous discharge ladder orders Stage 1 ahead of Stage 2 while holding effectors quiescent via continuous pure-denominator shunting; crucially, even full washout back to `0` pays strictly positive mechanical transition work (`W_int > 0`) — offline maintenance is thermodynamically paid work, never a free reset. Moreover, whenever a supercritical restorative shelter latch ($m_s > 4 g_L/g$) shutters external sensory wake-shunts to `0`, non-negative energy replenishment alone cannot wake it (`r0_positive_cone_single_node_erase_impossibility`), requiring a **third phase: an internal unshuttered Dawn-Arousal exit shunt** $D_{\mathrm{int}}^0 > m_s/4 - g_L/g$ (`selfShutteredHarbor_permanentLock_iff_missingInternalExitShunt`; confirmed non-invasively in Phase 7 `RP-5` archived internal reverse-probe cohort (`RP-1..RP-5`; independently demonstrated synthetically in `examples/reproduce_relic_synthetic_demos.py`), where observation-dose `m = 8` occupancy saturates at `0.9259` below Blanket Latch Flood while 3-phase Night-Harbor + Dawn exit prunes `-37.0%` of `m = 6` surface dyads and preserves `99.4%` of `m = 8` deep holding latches).

---

## 2.6 Subtractive-Scar `2M` Burn vs. Pure-Denominator Shunt Immunity

Book 1 `§0.2` distinguished four regimes of surface stillness. Dynamically, choosing between **subtractive counter-balancing** (`N^+ ≈ N^- = M`) and **pure-denominator shunting** (`N^+ = N^- = 0, D^0 > 0`) determines whether a repaired or suppressed system remains stable over quiet intervals:

| Suppression Mechanism | Equilibrium Net Output | Continuous Load Burn | Differential-Decay Drift in Silence | Post-Release Fragility |
| :--- | :--- | :--- | :--- | :--- |
| **Subtractive Counter-Balance** (`+M` vs. `-M`) | `0` | **`2M > 0`** (`opposingConductances_zeroNetEquilibrium_strictPositiveBurn`) | **Spontaneously inverts sign** when fast compensation decays faster than slow scar (`asymmetric_decay_flips_balanced_scar`, `asymmetric_decay_iterated_scar_dominance`) | **`21×` wider perturbation fragility corridor** (`repaired_channel_fragility_window_strictly_wider`) |
| **Pure-Denominator Shunt** (`D^0 > 0, N^+ = N^- = 0`) | `0` | **`0` numerator cancellation** (`theia_pureShunt_zeroNumerator_jitterImmunity`) | **Exact `0` drift & zero rebound** (`theia_subtractiveScar_unmasking_vs_pureShunt_jitterImmunity`) | **Jitter-immune suppression**; extinguishes surface expectations while sparing deep cores (`hp3_omissionShunt_monotoneExtinguish_preservesDeepF4a`) |

Because no native erase operator exists, systems that suppress unwanted attractors by piling opposing subtractive force on top of intact scars carry hidden metabolic drag and latent rebound bombs. Clean suppression requires either pure-denominator shunting or targeted internal disinhibition paired with fresh forward construction.

---

## Chapter 2 Summary & Theorem Anchors

| Dynamical Result | Verified Formal Backing |
| :--- | :--- |
| Local degree-rigidity thresholds (`K_16 / K_17 / K_18` vs. `C_n(1..6)`), silent majority revision & self-terminating recall | `collectiveRelabel_noRestoringFixedPoint`, `collectiveRelabel_restoringFixedPoint`, `noveltyWriteGate_lt_inverseDegree`, `flippedConfig_fieldSign_iff_minorityBroken`, `energyArousal_gateDifference_identity`, `energyArousal_gateNeverInverts` |
| External-amplitude core shielding vs. internal disinhibition, supralinear (`k >= 2`) upstream flanking, fan-out dilution & chiral DC backlash | `theia_externalAmplitude_monomial_strictlyLtOne`, `theia_externalAmplitude_coreRigidity_shielding`, `theia_internalDisinhibition_shuntOverride_unlocksCore`, `r5_linear_two_hop_shunt_flux_no_free_lunch`, `r5_quadratic_two_hop_upstream_amplification_iff`, `divTarget_gainIndependent_dilution_ceiling`, `chiralDCAdaptation_steadyState_and_rebound` |
| Two-sided viability corridor, discrete integer granularity, Dale `317/77` closure, `3218/737` 2-hop disinhibitory rebound & `O(T)` dormant frontier cure | `theia_blanketLatchFlood_collapses_differentialMargin`, `theia_sparseLatch_strictlyPositive_differentialMargin`, `static_high_tonic_shunting_traps_catatonia`, `r11_integer_granularity_blind_spot_iff`, `r11_monomial_refinement_stretches_band_width`, `r11_positive_cone_shunt_compensation_reversibility_iff`, `r24_continual_append_only_developmental_closure_horizon_iff`, `r24_shared_shunt_chain_backward_rememorization_iff`, `r24_disjoint_gated_continual_unlearning_zero_backward_rememorization`, `r24_dormant_reserve_recruitment_preserves_goldilocks_width_all_T`, `chartAtlas_dormantTerritory_exactZero_and_zeroDrag` |
| Supercritical `64/11` consolidation, `12×` pruning window, $1/\sqrt{d_0 - 6/11}$ critical slowing, shared-clique anti-co-calcification & 3-phase restorative cycle | `theia_order2_asymmetricDark_stepContraction`, `theia_canonicalConstants_cooperativeConsolidation_and_sleepPruning`, `plinko_twelveFold_divisiveConsolidation_window`, `r27_saddle_node_critical_slowing_down_bottleneck_velocity`, `plinko_sharedClique_noCoCalcification_and_opponentErasure`, `theia_singlePhaseSleep_consolidationPruning_impossibility`, `theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation`, `plinko_terrainModification_and_sleepWashout_noFreeReset`, `selfShutteredHarbor_permanentLock_iff_missingInternalExitShunt` |
| Subtractive `2M` burn & `21×` scar fragility vs. pure-denominator shunt immunity | `opposingConductances_zeroNetEquilibrium_strictPositiveBurn`, `repaired_channel_fragility_window_strictly_wider`, `asymmetric_decay_iterated_scar_dominance`, `theia_subtractiveScar_unmasking_vs_pureShunt_jitterImmunity`, `hp3_omissionShunt_monotoneExtinguish_preservesDeepF4a` |
