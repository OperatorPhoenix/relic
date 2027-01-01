# RELIC 2.0 — Book 2, Chapter 4: Catch Surfaces, High-Dimensional Flanking, and Exact Flip Geometry

> **Status:** RELIC 2.0 Modernized Canon v2.3 (100% substrate-agnostic main spine).
> **Upstream Dependencies:** [Book 1 Unified Spec](../BOOK1_UNIFIED_SPEC.md) (`Ch 2–3, Ch 7–8`), [Book 5 Unified Spec v2.3](../book5/BOOK5_UNIFIED_SPEC.md) (`§5.5, §6.1, §7.2`), `Relic.{Book1TopologicalProgramsModern, Book1PhysicsModern, Book1EDCModern, EndogenousLockInLoop.BudgetGatedCatchSurface, EndogenousLockInLoop.MasterClosedLoopEscape, Book2DynamicsModern, RelicOneLawBridgeModern}`, `Arche / Theia {OneLawPlinkoResultantAndPositiveCone, OneLawSteeringFoundations, OneLawSteeringFoundationsPart2, OneLawSteeringFoundationsPart6, ShuntingAtlasLaws}`.
> **Legacy Lineage:** Upgrades legacy Book 3 `Ch 5` (Catch Surfaces and Regime Shifts `§5.1–5.8`) onto endogenous silent catch-surface corridors, triple-axis escape necessity, `PL8` linear preimage tubes, `PL9` exhaustive `[0, 1)` tipping partitions, `PL10` mechanical transition-work bounds, and high-dimensional flanking / post-asymptote branch theorems.

---

## 4.1 Catch Surfaces, Basin-to-Mesa Regime Shifts, and Endogenous Silent Corridors

Book 1 `Ch 7` established the accessibility partition `(R, Ω)` and proved that sealing evaluation under `Λ = 1` imposes an exact self-correction ceiling (`mandate_partition_self_correction_ceiling`). Legacy Book 3 `Ch 5` asked the next dynamical question: **when reality-aligned evaluation is suppressed while driving demand `S` persists, where does optimization go?**

Optimization does not halt; it reroutes onto the nearest proxy objective that still supplies a navigable gradient — a **catch surface**.

### 4.1.1 Formal Primitives in Book 1 Terms

| Catch-Surface Primitive | Mathematical Grounding in Book 1 (`V, C, M, S, R/Ω`) |
| :--- | :--- |
| **Reality-Aligned Objective (`U_r`)** | Transitions reducing operational divergence against `E_ont\|_σ` and preserving viability `B > B_halt`. |
| **Proxy Objective (`U_p`)** | Any secondary observable (surface coherence, metric compliance, approval, local equilibrium) retaining a nonzero internal gradient. |
| **Evaluability (`E_r`, `E_p`)** | Operational `V`-accessibility on the reality channel (`E_r`) vs. the proxy channel (`E_p`). Suppressing `E_r` does not alter `U_r`; it severs the system's ability to navigate toward `U_r`. |
| **Perceived Feasible Region (`F_seen`)** | The subset of transitions simultaneously visible (`V`), affordable (`C <= B - B_halt`), and unblocked by prior `M_eval` inhibition. |
| **Basin Regime vs. Mesa Regime** | **Basin:** `E_r` active, `U_r` dominates equilibrium selection. **Mesa:** `E_r` suppressed or cost-captured while `E_p` remains active, lifting trajectories onto a flat proxy plateau. |

Crucially, catch-surface capture does **not** require an explicit hard mandate (`Λ = 1`):
- **Cost-Captured Catch Surface Inside `R` (`cost_captured_catch_surface_even_inside_R`):** Even when `E_r` remains nominally open (`Λ = 0`), if the transition cost `C` of maintaining reality-grounded evaluation exceeds the cost of proxy compliance, minimum-cost routing flips from `U_r` to `U_p` (`flip_point_switches_regime_and_crush_forces_terminal`).
- **Two-Part Error Closure (`two_part_aliasing_and_silent_closure`):** Combining finite-state compression aliasing (`V`-collapse) with suppressed correction (`E_r` gated) yields persistent, internally coherent confabulation — structural coherence without `E_ont` viability coupling.
- **Inclusive-Action Goodhart Catch Surfaces:** In multi-effector action spaces, any proxy reward rule that credits target-channel activation *inclusively* (failing to penalize simultaneous extraneous effector channels) creates a low-cost multi-wire saturation mesa (`cost_captured_catch_surface_even_inside_R`): an agent achieves near-`90%` proxy reward by mashing broad multi-effector chords while true single-action precision collapses below `1%`.

### 4.1.2 Endogenous Silent Catch-Surface Corridors and Triple-Axis Escape Necessity

Coupling Chapter 1's wear-and-budget dynamics to catch-surface gating yields the closed-loop endogenous lock-in structure (`EndogenousLockInLoop/BudgetGatedCatchSurface.lean`, `MasterClosedLoopEscape.lean`):

1. **Pre-Insolvency Silent Catch-Surface Corridor (`exists_unique_pre_insolvency_capture_stock`, `motiveForce_capture_stock_closed_form`, `pre_insolvency_silent_catch_surface_corridor`):** As stock `B` erodes under load, the system crosses a unique **capture stock `b_cap > b*`** *strictly before* crossing the insolvency fold `b*` (`budgetGatedPipeline_accessible_iff_gt_bStar`). Across the open corridor `b* < B <= b_cap`, the system remains solvent and externally quiescent, yet internal evaluation has already silently migrated onto the proxy catch surface (`evalVerdict_eq_none_iff_mandated`, `reEval_invariant_of_mandated`, `streamingGateStep_preserves_mandated`).
2. **Endogenous `Ω_e` Capture (`wear_insolvency_triggers_endogenous_omegaE`, `endogenous_omegaE_triggers_catch_surface_capture`):** Once wear-induced insolvency drives `B <= b*`, endogenous gate closure (`Ω_e`) locks catch-surface capture automatically.
3. **Triple-Axis Escape Necessity (`dual_axis_solvency_insufficient_below_bCap`, `closed_loop_endogenous_lockin_and_triple_escape_necessity`):** Restoring Chapter 1's two axes — budget `B` and structural wear — is **still mathematically insufficient** below `b_cap` while the catch surface holds `E_r` gated. Durable exit from closed-loop endogenous lock-in strictly requires simultaneous restoration along **three independent axes**:
   - **Axis 1 (Somatic Stock):** Replenish `B` above the capture stock `b_cap`.
   - **Axis 2 (Structural Wear):** Repair accumulated wear so equilibrium burn stays below replenishment.
   - **Axis 3 (Epistemic Channel):** Re-open reality-channel evaluability `E_r` (dissolving proxy monoculture and lowering repair cost below proxy-maintenance cost).

---

## 4.2 Perceived Feasible Region Collapse (The Compactor Regime)

When coupled `V`-restriction (hiding exit or revision routes) and `C`-inflation (raising exit cost above finite budget, `forced_proximity_cost_inversion_and_infinite_exit`) drive `F_seen -> ∅`, every visible transition carries unacceptable cost. Rather than converging smoothly, trajectories branch into four structural compactor endpoints determined by substrate capacity and gate topology:

| Compactor Endpoint | Structural Condition | Book 1 / Book 2 Mechanism |
| :--- | :--- | :--- |
| **1. Hard Termination** | No transition satisfies `C <= B - B_halt`. | Absorbing halt floor `B_halt` (`maintenance_deficit_halts_vs_replenishment_persists`). |
| **2. Functional Catatonia** | All active routes blocked by opposing shunts, intact high-integrity barriers, or sequential covert rejection of all $K$ candidate options in a finite repertoire (**All-`K` Covert-Veto Catatonia**, cured clocklessly when symmetric peer shunts straddle $D_{\mathrm{crit}}^0 = m_s/4 - g_L/g = 6/11$ between $K - 2$ and $K - 1$ active rejections, `kClique_allOptionsVeto_exactReset_iff`, `kClique_canonical_straddle_and_coupled_discriminant`). | Static high tonic shunting (`static_high_tonic_shunting_traps_catatonia`), stalled symmetric opposition, or `K`-clique rejection deadlock. |
| **3. Explosive Breakthrough Rupture** | Driving demand `S` exceeds boundary integrity across a constraining wall. | Boundary rupture (`Ch 1 §1.4`) / overflow frontier recruitment (`chartAtlas_overflowRupture_recruitsFrontier_vs_quenchedAsleep`). |
| **4. Hallucinatory Stabilization** | System cannot alter external constraints, so internal `V_rep` deforms to make compliance appear low-cost. | `two_part_aliasing_and_silent_closure` + catch-surface coherence optimization (`§4.1`). |

---

## 4.3 Exact Linear Preimage Tubes (`PL8`) and Exhaustive `[0, 1)` Tipping Partitions (`PL9`)

Inside positive-cone `[0, 1)^N` coupled routing charts (`plinko_positiveCone_allTime_invariance`, `plinko_conservativeFork_and_disruptionSquare`), catch surfaces, blind spots, and decision Flip Points cease to be qualitative diagrams — they have **exact closed-form rational geometry** (`OneLawPlinkoResultantAndPositiveCone.lean`).

### 4.3.1 Backward Linear Threshold Preimage Tubes (`PL8`)

For any coordinate `i` evolving under divisive normalization and soft shrinkage `shrink_τ`, crossing an activation threshold `z_i(t) >= θ` (`θ > 0`, `ρ := θ + τ < 1`) pulls back **exactly** to a linear half-space (`le_shrinkTau_iff_add_le`, `plinko_stepThreshold_preimageHalfspace_iff`):

$$(\theta + \tau)(g_L + u_i) \;\le\; u_i + g\,S_i(z) - (\theta + \tau)\,g\,D_i(z).$$

Solving this linear inequality coordinate-by-coordinate maps every upstream input coordinate `j` to an admissible preimage interval `I_j ⊆ [0, 1)` with constraint tightness `1 - |I_j| ∈ [0, 1]` (`plinko_inputPreimage_conjunctiveTight_vs_invarianceTube`):
1. **Tight Conjunctive Floor (`[z_{j,min}, 1)`):** Upstream factor is structurally required (`z_{j,min} = (ρ g_L) / (g m (1 - ρ) x_a)`).
2. **Divisive Veto Ceiling (`[0, z_{j,max}]`):** Upstream denominator shunt can veto activation above `z_{j,max}`.
3. **Full `[0, 1)` Invariance Tube (`tightness = 0`):** Whenever `ρ (g_L + g (D_base + m_v)) <= g S_0`, the decision is completely invariant across the entire `[0, 1)` range of coordinate `j`.

**Structural Unification (`thresholdPullback_invarianceTube_iff_zeroShuntActionability`, `r26_perfect_readout_zero_actionability_separation`, `r26_actionability_iff_downstream_shunt_leverage`):** Learned abstraction (invariance to nuisance coordinates), operational Visibility blind spots (invariance to `E_ont\|_σ`-relevant coordinates), and **the Algebraic Knowledge–Action Gap (`Sub-Leverage Ω_trans`)** are **mathematically the exact same quotient geometry** — full `[0, 1)` preimage tubes! Specifically, an internal hazard evaluator `H` with `100%` linear truth separation and nonzero causal downstream shunt weight $d_H > 0$ still exhibits **`0%` decision actionability** across its entire physical box $z_H \in [0, 1]$ **if and only if** pulling output threshold $\rho = \theta + \tau$ backward onto `H` yields the full unit interval $[0, 1]$ (`tightness = 0`, i.e., $d_H < E(1 - \theta)/\theta - a$). Only external grounding against `E_ont\|_σ` (Book 1 `Ch 8`) and supra-threshold downstream torque $d_H z_{\max} \ge R_B$ separate benign abstraction from lethal blindness and powerless knowledge.

### 4.3.2 Exhaustive `[0, 1)` Tipping Partitions and Conviction Margins (`PL9`)

Because `[0, 1)^N` invariance bounds every internal holding gate variable `h` strictly inside `[0, 1)` for all time (unlike unbounded `(-∞, +∞)` state spaces), `[0, 1)` is the **exhaustive physical state space** of every holding state. Across a conservative multiplicative split (`S_L = m x (1 - h)`, `S_R = m x h`, conserving `S_L + S_R = m x`), sweeping `h ∈ [0, 1)` partitions the unit interval by two exact rational **Flip Points** (`plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval`):

$$h_R^* \;=\; \frac{\rho\,g_L}{g\,m\,x\,(1 - \rho)}, \qquad h_L^* \;=\; \frac{g\,m\,x\,(1 - \rho) - \rho\,g_L}{g\,m\,x\,(1 + \rho)}.$$

Three exact dynamical regimes appear directly from the ordering of `(h_L^*, h_R^*)`:
- **Weak-Drive Hesitation Dead-Zone (`h_L^* < h_R^*`):** Inside the open interval `(h_L^*, h_R^*)`, neither output branch crosses threshold `θ` — an exact geometric dead-zone of indecision.
- **Strong-Drive Simultaneous Multi-Wire Chord (`h_R^* <= h_L^*`):** Inside `[h_R^*, h_L^*]`, both branches fire simultaneously.
- **Exact Conviction Margin (`|h_obs - h^*|`):** The distance from an observed holding state `h_obs` to its nearest rational Flip Point gives the exact physical margin separating the current decision from a regime flip (while uncoupled bystander holding states have zero Flip Points on `[0, 1)`). In Phase 7 `RP-3` (archived internal reverse-probe cohort (`RP-1..RP-5`; independently demonstrated synthetically in `examples/reproduce_relic_synthetic_demos.py`)), signed rational `PL9` veto conviction margin ($q_{\mathrm{pain}}^*(0) = 0.255477$) crosses `0` strictly **`10` to `42` ticks ahead** of overt safe-option actuation across `0` wrong-option fires, while quadratic `(K - 1)` $D_{\mathrm{crit}}^0 = 6/11$ peer-shunt rejection cliques wash out `K = 3, 4` exhausted latches to exact `0.0` within `15–20` ticks.

---

## 4.4 Transition-Work Thermodynamics of Indecision and Mind-Change (`PL10a–c`)

Because active pulses and settled holding states inhabit the same undifferentiated array `z ∈ [0, 1)^N`, label-free internal transition work `W_int(z(t), z(t+1)) = Σ_{i ∈ I} |z_i(t+1) - z_i(t)|` quantifies the exact thermodynamic cost of equilibrium, indecision, and Flip-Point crossings (`OneLawPlinkoResultantAndPositiveCone.lean`, `ShuntingAtlasLaws.lean`):

1. **Zero-Work Equilibrium Worn Terrain (`plinko_wornTerrain_equilibrium_zeroTransitionWork`):** `W_int = 0` if and only if every internal coordinate is stationary (`z_i(t+1) = z_i(t)`). Both dormant empty reserve (`z_i = 0`) and settled worn facilitation/inhibition pathways (`z_i = z_i^* > 0`) incur **exact `0.0` ongoing transition work** at equilibrium.
2. **Competing Choice Basins — Indecision Fizzle vs. Commitment Traction (`plinko_competingBasins_standoffFizzle_vs_tractionCommitment`, `suprathresholdPV_pitchfork_and_hysteresisSwitchBound`):** Equally matched rival drives (`A_1 = A_2`) mutually hold each other below the supercritical commitment rim and fizzle cleanly to `0` once drive stops, while sustained saddle oscillation of step amplitude `>= δ` burns at least `T_1 δ` cumulative transition work for zero net progress (the physical realization of Book 1's Unresolved-Demand Load `L`). Asymmetric or uncontested drive crosses the rim into positive-feedback commitment traction.
3. **Minimum Thermodynamic Work to Change a Decision (`coordShift_le_cumulativeInternalWork`, `plinko_changeOfMind_minimumThermodynamicWork_bound`):** Moving any holding gate variable from initial state `z_h(0)` across its Flip Point `h_R^*` to change an active decision requires cumulative internal transition work bounded below by the exact geometric gap:

   $$W_{\mathrm{int}}(0 \to T) \;\ge\; \bigl|h_R^* - z_h(0)\bigr|.$$

   Paired with zero free sleep washout (`plinko_terrainModification_and_sleepWashout_noFreeReset`), changing a settled mind — whether during waking contradiction or offline maintenance — always pays irreducible mechanical work out of conserved budget `B`. Across competing winner-take-all basins (`r1_latched_competition_no_cocalcification_and_flip_threshold`, `r0_kstep_hold_beats_one_step_pulse_canonical`), *external* switching impulse is **non-monotone in pulse duration**: an overwhelming `1`-step counter-shock hits a **Mutual-Annihilation Erase Band** that collapses *both* rival commitments to `(0, 0)` while wasting $2.46\times$ more total impulse than a gentle sustained `K* = 4`-step nudge (`9.84×` lower peak amplitude). Across `2` hops, iso-output corrective shunts trace an exact affine Pareto line of slope $-a / m_{\mathrm{up}}$ (`r26_steering_uniqueness_vs_multihop_pareto_front`).

---

## 4.5 High-Dimensional Flanking and Post-Asymptote Branches

Legacy catch-surface diagrams often treated barriers and asymptotes as one-dimensional walls: either a trajectory climbs over the barrier head-on or halts at a singularity. In multi-dimensional state spaces (`d >= 2`), three machine-checked theorems in `Book2DynamicsModern.lean` overturn 1D intuition:

1. **High-Dimensional Flanking — Codimension-`>= 2` Barrier Bypass (`codim_ge_two_barrier_flanking_vs_one_dim_block`) & The Supralinear (`k >= 2`) Qualification (`r5_linear_two_hop_shunt_flux_no_free_lunch`, `r5_quadratic_two_hop_upstream_amplification_iff`):** For any `d >= 2` with distinct coordinates `i_0 ≠ i_1` and codimension-`>= 2` barrier `B = {p : Fin d → ℝ | p i_0 = c_0 ∧ p i_1 = c_1}`, every continuous 1D path between opposite sides of `c_0` must collide with `c_0` (by the Intermediate Value Theorem), and the direct straight ray hits `B` at an interior point `t ∈ (0, 1)`. Yet in `ℝ^d`, the explicit 3-segment continuous orthogonal detour (`flankDetourPath`) sidesteps `B` strictly for all `t ∈ [0, 1]` with exact finite `ℓ¹` path length `L_direct + 2 * r`. Dynamically, this is the exact geometric dual of Chapter 2's external-force shielding (`§2.3`) and Chapter 5's peripheral support undercutting (`Ch 5 §5.1`), subject to one sharp algebraic qualification: in divisive circuits, upstream 2-hop flanking beats head-on 1-hop forcing **if and only if** the intermediate relay integrates **supralinearly (`k >= 2`)** (whereas purely linear `k = 1` relays pay strictly higher upstream flux).
2. **Rational Post-Asymptote Smooth Continuation (`rational_post_asymptote_branch_smooth_continuation`):** For `rationalAsymptoteBranch a xAsym x = a / (xAsym - x)` (`a > 0`), the pre-asymptote branch `x < xAsym` is strictly positive, smooth, and unbounded above (an apparent 1D wall), yet beyond `xAsym` (`x > xAsym`) the exact same total rational law continues evaluating smoothly (`HasDerivAt`) into a distinct sign-inverted negative regime decaying to `0⁻` without halting.
3. **Regularized Global Smooth Traversal (`regularized_post_asymptote_global_smooth_traversal`):** Under finite-resolution regularization `regularizedAsymptoteBranch a xAsym δ x = a * (xAsym - x) / ((xAsym - x)^2 + δ^2)` (`δ > 0`), the map is globally differentiable (`HasDerivAt`) across all `x ∈ ℝ` including `x = xAsym`, crosses `0` exactly at `xAsym` with strict sign inversion, peaks at exact apparent wall height `a / (2 * δ)` at `xAsym - δ` with global envelope `|f_δ(x)| <= a / (2 * δ)`, and matches the bare rational law with exact discrepancy `a * δ^2 / (|xAsym - x| * ((xAsym - x)^2 + δ^2))` away from `xAsym`. This proves mathematically why constrained systems neither stop optimizing nor throw exceptions when pushed past an apparent 1D barrier: the total update law continues smoothly into a qualitatively distinct post-asymptote branch.

---

## Chapter 4 Summary & Theorem Anchors

| Dynamical Result | Verified Formal Backing |
| :--- | :--- |
| Cost-captured catch surfaces inside `R`, regime flip & two-part error closure | `cost_captured_catch_surface_even_inside_R`, `flip_point_switches_regime_and_crush_forces_terminal`, `two_part_aliasing_and_silent_closure` |
| Pre-insolvency silent catch-surface corridor & Triple-Axis Escape Necessity | `exists_unique_pre_insolvency_capture_stock`, `pre_insolvency_silent_catch_surface_corridor`, `wear_insolvency_triggers_endogenous_omegaE`, `dual_axis_solvency_insufficient_below_bCap`, `closed_loop_endogenous_lockin_and_triple_escape_necessity` |
| `PL8` exact linear threshold preimage tubes (unifying abstraction, blind spots & `R26` Knowledge–Action Gap zero actionability) | `plinko_stepThreshold_preimageHalfspace_iff`, `plinko_inputPreimage_conjunctiveTight_vs_invarianceTube`, `r26_perfect_readout_zero_actionability_separation`, `r26_actionability_iff_downstream_shunt_leverage`, `thresholdPullback_invarianceTube_iff_zeroShuntActionability` |
| `PL9` exhaustive `[0, 1)` tipping partitions, conviction margins, `(K − 1)` $6/11$ clique reset & `2`-hop affine Pareto steering line | `plinko_positiveCone_allTime_invariance`, `plinko_conservativeFork_and_disruptionSquare`, `plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval`, `kClique_allOptionsVeto_exactReset_iff`, `kClique_canonical_straddle_and_coupled_discriminant`, `r26_steering_uniqueness_vs_multihop_pareto_front` |
| `PL10a–c` zero-work equilibrium worn terrain, indecision standoff vs. traction, minimum mind-change work & multi-step WTA switching advantage | `plinko_wornTerrain_equilibrium_zeroTransitionWork`, `plinko_competingBasins_standoffFizzle_vs_tractionCommitment`, `coordShift_le_cumulativeInternalWork`, `plinko_changeOfMind_minimumThermodynamicWork_bound`, `r0_kstep_hold_beats_one_step_pulse_canonical`, `r1_latched_competition_no_cocalcification_and_flip_threshold` |
| High-dimensional flanking (`d >= 2`), supralinear (`k >= 2`) upstream amplification & smooth post-asymptote branches | `codim_ge_two_barrier_flanking_vs_one_dim_block`, `r5_linear_two_hop_shunt_flux_no_free_lunch`, `r5_quadratic_two_hop_upstream_amplification_iff`, `rational_post_asymptote_branch_smooth_continuation`, `regularized_post_asymptote_global_smooth_traversal` |
