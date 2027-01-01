# RELIC 2.0 — Book 2, Chapter 1: Escape Routes, Hysteresis, and Dual-Axis Lock-In

> **Status:** RELIC 2.0 Modernized Canon v2.3 (100% substrate-agnostic main spine).
> **Upstream Dependencies:** [Book 1 Unified Spec](../BOOK1_UNIFIED_SPEC.md) (`Ch 2–5, Ch 7–9`), [Book 5 Unified Spec v2.3](../book5/BOOK5_UNIFIED_SPEC.md) (`§7.2`), `Relic.TwoTimescaleEDCHysteresis.*`, `Relic.Book1PhysicsModern`, `Relic.Book1EDCModern`, `Relic.RelationalCalculusModern`, `Relic.Book2DynamicsModern`, `Relic.RelicOneLawBridgeModern`, `Arche / Theia {OneLawSteeringFoundations, OneLawSteeringFoundationsPart3, OneLawSteeringFoundationsPart4}`.
> **Legacy Lineage:** Replaces legacy Book 3 `Ch 2` (Escape Routes and Training Consequences), `Ch 3` (Activation Momentum and Blocking), the purely mathematical Care-vs-Control separation core of `Ch 1`, and the substrate-neutral baseline physics of `App A §G.11`. All 2026-02 synthetic toy neural-network experiments (`Ch 10–11`) are retired; ML-specific translations route to Book 4's Quarantined ML Appendix; the Steel character study and interpersonal diagnostics route to Books 3 & 4 (see editorial-lineage archive (maintained outside public reader chapters)).

---

## 1.1 From Static Invariants to Path-Dependent Failure Dynamics

Book 1 established the static architecture of any finite-budget, visibility-bounded, history-bearing dynamical system over `(V, C, M, S)` with conserved stock `B > B_halt`, accumulated unresolved load `L`, structural integrity `I_int`, operational environment `E_ont`, and accessibility partition `(R, Ω)`. Book 2 derives what such systems **do over time** once driven out of equilibrium by sustained demand, narrow experience, structural wear, and resource depletion.

The central dynamical surprise of Book 1's no-reset memory law (`M_eval` admits no native internal erase operator) is that **loss of behavioral flexibility is not passive decay**. When a system repeatedly executes a narrow set of transitions under exclusion of alternatives, it does not merely forget unused pathways; it actively deforms its own routing geometry and external terrain so that incoming evidence pushes *harder* into the entrenched attractor, and structural wear shifts the viability threshold even after external cues are restored.

---

## 1.2 Escape-Route Differential, Co-Option, and Irreversible Wear Hysteresis

Consider a history-bearing transition system whose capacity to switch from an entrenched default trajectory to an alternative trajectory depends on a cue signal, a restorative escape weight, and accumulated structural wear / environmental sedimentation (`TwoTimescaleEDCHysteresis/EscapeRouteHysteresis.lean`).

### 1.2.1 Exact Escape Switch Differential and Co-Option Lock

The instantaneous sensitivity of the alternative-trajectory margin to an external corrective cue defines the **escape switch differential** (`escape_switch_differential_exact`). Two qualitatively distinct regimes arise:

| Regime | Escape Switch Differential | Dynamical Response to Stronger Corrective Cue |
| :--- | :--- | :--- |
| **Flexible (Escape Route Open)** | Strictly positive (`> 0`) | Increasing the corrective cue strictly increases the margin toward the alternative trajectory. |
| **Co-Opted (Anti-Escape Route)** | Strictly negative (`< 0`) | Increasing the corrective cue strictly **reinforces** the entrenched default trajectory (error amplification). |

**Theorem (Co-Option Blocks All Positive-Cue Recovery — `cooption_blocks_all_positive_cue_recovery`):**
Once the effective coupling sign flips into the co-opted regime, **no arbitrarily large positive external cue** can lift the alternative margin above the switching threshold. Pushing harder along the same cue channel does not overcome co-option; it deepens lock-in.

This separates two failure modes that look identical under passive observation:
1. **Passive Atrophy (Zero Slope):** Unused routes flatten out; a sufficiently strong cue or fresh pathway construction can still re-open them.
2. **Active Co-Option (Negative Slope):** Unused dimensions are recruited to reinforce the dominant attractor; stronger external contradiction amplifies the wrong output.

### 1.2.2 Irreversible Wear Hysteresis

Even when external cues are restored to their pre-strain values, the trajectory does not return to its prior switching boundary:

- **Irreversible Wear Hysteresis (`irreversible_wear_hysteresis_after_cue_restore`):** Cumulative structural wear (`wear_eq_init_add_mul_count`, `wear_monotone_along_trajectory`) permanently offsets the switching threshold. Restoring the exact cue that previously triggered an escape leaves the system stuck below threshold.
- **Restorative Push Lower Bound (`hysteresis_restorative_push_lower_bound`) & Overshoot Control (`lipschitz_hysteresis_overshoot_bound`):** Overcoming accumulated wear requires a strictly larger restorative push bounded below by the accrued wear deficit, while Lipschitz continuity bounds how fast the trajectory can recover without overshooting into instability.
- **Forgetting Does Not Erase the Wear Scar (`quiescentTraj_evalMem_and_wear`, `forgetting_does_not_erase_wear_scar`, `additive_cost_aliasing_breaks_under_quiescence`):** Quiet periods allow transient evaluative memory (`M_eval`) to relax, yet the underlying structural wear stock does not vanish; two states that look cost-identical during active drive diverge cleanly during quiescence because transient compensation fades while structural wear remains.

---

## 1.3 Two-Timescale Terrain Sedimentation and Morse-Fold Extinction

Because a history-bearing agent acts inside an operational environment `E_ont` that evolves on a slower timescale (Book 1 `Ch 8`), repeated execution carves persistent **fossilized terrain** (`fossilized_edc_conservation_mediated_shift`, `terrain_sedimentation_closed_form`, `terrain_sedimentation_permanent`, `terrain_ge_Eeq_of_nonneg`):

1. **Safe Sedimentation Corridor (`edc_safe_sedimentation_corridor`):** Below a critical sedimentation rate, external terrain deformation remains compatible with an open escape margin.
2. **Escape Extinction (`edc_escape_extinction_hits_margin_zero`):** Sustained uncompensated sedimentation drives the escape margin all the way to exact `0`.
3. **No Linear Interior Rebirth (`edc_linear_escape_no_interior_rebirth`) vs. Morse-Fold Necessity (`edc_escape_rebirth_requires_morse_fold`):** Under purely linear escape response, once the interior escape route extinguishes, no smooth interior parameter adjustment re-creates it. Re-opening an extinguished escape route requires a genuine nonlinear **Morse fold** (creating a new branch / saddle-node pair) rather than scaling existing linear gain.
4. **Cancellation Wear Shrinks the Flip Radius (`edc_cancellation_wear_shrinks_flipRadius`) & Even-Order Negative-Shock Rebound (`r0_even_order_rebound_trap`):** Relying on internal countervailing cancellation to suppress an entrenched route shrinks the remaining perturbation radius before irreversible flip, compounding Book 1 `Ch 5`'s `2M` burn and `21×` fragility expansion (`opposingConductances_zeroNetEquilibrium_strictPositiveBurn`, `repaired_channel_fragility_window_strictly_wider`). Worse, on any quadratic (`k = 2`) self-sustaining attractor, slamming an excessive direct negative shock overshoots past the mirror separatrix $-z_-$ where $(-z)^2 > 0$ **re-ignites the entrenched positive attractor** (`r0_even_order_rebound_trap`).

### 1.3.1 Exact Append-Only Rehabilitation Calculus (`R17–R18`) and Depth-$L$ Nested-Trap Escape Veto

Inside positive-cone no-reset topologies (`0` weight deletion, bounded integer shunt cap $M = 8$), `OneLawSteeringFoundationsPart3` and `Part4` resolve escape-route extinction and rehabilitation into exact rational phase boundaries:
1. **1-Hop Impulsive Addiction Wall & Parameter-Free Goldilocks Window (`r17_append_only_impulsive_addiction_wall_iff`, `r17_quenched_shortcut_and_completion_gate_goldilocks_window_iff`, `r17_over_quenching_paralysis_wall`):** Local 1-hop pure-denominator shunting at an entrenched shortcut node succeeds **if and only if** shortcut multiplicity satisfies $m_1 \le m_{1,\mathrm{crit}} = (a + M x_c)\theta / (x_c(1 - \theta)) = 2296/429 \approx 5.352$ (`m_1 ∈ {6, 7, 8}` are permanently 1-hop addicted). Above $d_{\min}$ and below over-quenching paralysis $d_{\max}$ sits a **parameter-free Goldilocks rehabilitation window** $W = m_2 z_s(1 - \theta)/\theta = 39/28$ strictly independent of $m_1, x_c, a$, navigated without overshoot by minimal error-driven `+1` stopping (`r17_error_driven_minimal_stopping_avoids_paralysis`).
2. **2-Hop Upstream Flanking Bonus & Bypass Widening (`r18_two_hop_linear_addiction_rehabilitation_wall_iff`, `r18_two_hop_linear_rehabilitation_bonus_xc_independent`, `r18_bypass_completion_gate_widens_goldilocks_window`, `r18_quadratic_shortcut_superlinear_rehabilitation_advantage`):** Stepping `1` hop upstream (`Cue -> Relay -> Action`) adds an $x_c$-independent rehabilitation bonus $+224/143 \approx 1.566$ (rescuing 1-hop-irreversible `m_1 ∈ {6, 7}`), widens the safe Goldilocks corridor **`2.66×`** whenever the newly constructed safe completion path bypasses the damaged relay, and achieves **`4.951×` superlinear rescue of maximum-strength `m_1 = 8` shortcuts** across a quadratic (`k = 2`) relay — with **zero weight deletion**.
3. **Depth-$L$ Nested-Trap Escape Veto (`depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief`):** In any chained modal trap of depth $L \ge 2$ (`{0, 1, ..., L}` where `0` is escaped free space and `exit` steps $d \mapsto d - 1$), every intermediate escape step $L \to L - 1 \ge 1$ remains inside the trap macro-state. If somatic discomfort or penalty depends solely on macro-state membership ($\mathrm{loss}(d) = \ell_0 > 0$ for all $d \ge 1$) rather than step-wise exit progress ($\Delta d < 0$), an action-contingent deliberative critic associates the true `exit` action with punishment, crosses its veto threshold after the first intermediate step, and **endogenously vetoes the only escape route** — whereas monotone step-progress relief ($\Delta d < 0 \implies \mathrm{loss} = 0$) keeps `exit` dread identically `0` and escapes in $L$ steps for every $L \in \mathbb{N}$.

---

## 1.4 Traversal Momentum, Boundary Rupture, and Budget-Gated `Ω` Entry

Legacy Book 3 `Ch 3` noticed that identical static barriers behave differently depending on the speed and force of incoming state transitions. Stripped of neural-network weight-matrix lock-in, this is a universal consequence of Book 1 `Ch 2`, `Ch 4`, and `Ch 7`:

- **Traversal Pressure vs. Boundary Integrity:** At any state, Book 1's instantaneous driving demand `S` has magnitude `S_mag >= 0` and direction, while a blocking boundary or evaluation gate possesses finite structural integrity (load-bearing capacity). At low traversal pressure (`S_mag` small relative to barrier integrity), the boundary deflects flow cleanly into the `R`-evaluation path. When traversal pressure exceeds boundary integrity, the boundary undergoes **boundary rupture** (Book 1 `Ch 4`), allowing state flow to crash through an evaluation gate that still exists syntactically.
- **Two Failure Polarities Under High Traversal Pressure:**
  1. **Crash-Through (Panic / Unverified Execution):** Traversal pressure ruptures weak or mismatched barriers; trajectories execute locally coherent paths that bypass verification (`Ω`-like outcome despite nominal `R`-structure).
  2. **Stalled Collision (Paralysis / Indecisive Load):** High traversal pressure meets intact opposing barriers without a low-cost detour; the system either stalls at zero net output while burning `2M` antagonistic load or oscillates around an indecisive saddle burning `>= T_1 δ` internal transition work (`Ch 4 §4.4`).

### 1.4.1 Unique Budget Fold Stock `b*` and Endogenous `Ω` Trap

Coupling traversal demand to the conserved somatic/operational budget `B > B_halt` yields a sharp, substrate-independent phase boundary (`TwoTimescaleEDCHysteresis/BudgetFlipAndTrap.lean`, `RationalCubicAndDoubleLockIn.lean`):

- **Unique Fold Stock `b*` (`exists_unique_general_omega_flip_stock`, `exists_unique_omega_flip_stock`, `omegaGap_eq_zero_iff_flipCubic_eq_zero`):** For any fixed stress, resistance, and evaluation-payoff parameters, there exists a **unique critical budget threshold `b*`** separating the `R`-accessible regime from the `Ω`-dominated regime (`general_omega_dominates_iff_le_bStar`, `omega_dominates_iff_le_bStar`).
- **Exact Comparative Statics of `b*`:**
  - Higher external stress or strain strictly **raises** `b*` (`general_bStar_strictMono_in_stress`, `bStar_strictMono_in_stress`) — more reserve budget is required merely to remain inside `R`.
  - Higher internal resistance strictly **raises** `b*` (`bStar_strictMono_in_resistance`).
  - Higher usable capacity or evaluation payoff strictly **lowers** `b*` (`general_bStar_strictAnti_in_capacity`, `general_bStar_strictAnti_in_epa`, `bStar_strictAnti_in_epa`).
- **Depletion Spiral and Endogenous `Ω` Trap (`general_omega_trap_invariant_without_generative_pay`, `general_depletion_spiral_fizzle_tendsto_zero`, `general_endogenous_R_pay_cannot_escape_omega_trap`):** Once stock `B` drops to or below `b*` without an exogenous generative replenishment channel (`r_in >= C_m`, Book 1 `Ch 8`, `maintenance_deficit_halts_vs_replenishment_persists`), the system enters an invariant `Ω`-trap: endogenous `R`-channel payoffs are gated off and **cannot lift the system back out of `Ω`**, driving budget monotonically down the depletion spiral toward `B_halt`.

---

## 1.5 Double Lock-In and Dual-Axis Restoration Necessity

Combining irreversible structural wear (`§1.2`) with budget-gated `Ω`-entry (`§1.4`) produces **Double Lock-In** (`TwoTimescaleEDCHysteresis/RationalCubicAndDoubleLockIn.lean`):

1. **Wear-Induced Insolvency (`general_wear_induced_insolvency_forces_omega_entry`, `wear_induced_insolvency_forces_omega_entry`):** Accumulated structural wear inflates maintenance and switching costs until a previously viable budget `B` crosses below the shifted fold `b*(wear)`, forcing endogenous entry into `Ω` even with zero drop in external income.
2. **Single-Axis Bailout Relapse (`general_single_axis_budget_bailout_relapses_without_wear_repair`, `single_axis_budget_bailout_relapses_without_wear_repair`):** Injecting fresh budget `B` alone — without repairing structural wear — yields only a temporary excursion above `b*`; the inflated wear burn immediately drains the bailout and drives the system right back into `Ω`.
3. **Dual-Axis Restoration Necessity (`general_double_lock_in_dual_axis_restoration_necessity`, `double_lock_in_dual_axis_restoration_necessity`):** Durable exit from Double Lock-In strictly requires **simultaneous** restoration on two independent axes: (i) replenishing stock `B` above `b*` AND (ii) repairing structural wear so equilibrium maintenance drops back below replenishment (`r_in >= C_m`). *(In Chapter 4, endogenous catch-surface capture adds a third mandatory axis — `E_r` accessibility — yielding Triple-Axis Escape Necessity.)*
4. **Multi-Coordinate Point-of-No-Return Horizons & Checkpointing Poisoning:** Beyond 1D scalar fold thresholds `B_halt < b*`, embodied multi-resource state spaces exhibit **Multi-Coordinate Point-of-No-Return Horizons** — states where nominal scalar progress or cumulative score hits an all-time high *after* the trajectory has already crossed a finite-step absorbing failure boundary (for example, surviving inside an inescapable confrontation at `1` remaining vitality unit, or entering an uncheckpointed arena with `0` remaining effector capacity so every legal action sequence terminates in collapse within `1–k` steps). Any elitist archiving or branching rule (`Book3IdentityModern.lean`) that selects checkpoints by scalar progress without a multi-axis forward-viability predicate systematically propagates horizon-crossed states and poisons entire descendant lineages.

---

## 1.6 Strain-Revealed Separation of Autonomy-Preserving vs. Dependency-Enforcing Coupling

Book 1 `Ch 9` separated complementary division of labor from unilateral exploitation via bilateral cross-viability (`division_of_labor_orthogonal_positive_viability`, `asymmetric_exploitation_separated_from_division`), and Book 1 `Ch 8` proved that raising exit cost `C_exit` above `C_reconf` inverts selection from exit to forced reconfiguration (`forced_proximity_cost_inversion_and_infinite_exit`). A central dynamical consequence governs how two structurally opposite coupling regimes behave as strain rises:

- **Autonomy-Preserving Coupling (Care-Structured Topology):** Maintains low-cost reachable paths into `R` (`Λ = 0`) for the coupled agent across the operational envelope; strain is absorbed or routed through accessible evaluation rather than sealing `Ω` (`mandate_partition_self_correction_ceiling`).
- **Dependency-Enforcing Coupling (Control-Structured Topology):** Preserves apparent support and low friction only inside compliant sub-lanes while gating off independent exit and sealing `R`-access whenever the coupled agent diverges.

**Dynamical Pooling and Critical Separation (`strain_revealed_care_vs_control_viability_separation`, `multi_step_care_vs_control_escape_failure_order`):**
1. **Low-Strain Pooling (`s <= s_0`):** Across the entire low-strain domain `s <= s_0`, autonomy-preserving (`careViabilityMargin`) and dependency-enforcing (`controlViabilityMargin`) couplings produce **identically equal surface outputs** (`∀ judge, judge (surfCtrl s) = judge (surfCare s)`) and **identically equal viable margins** (`mCtrl s = mCare s > M_fail`). Across any multi-step low-strain schedule (`∀ k < T, sched k <= s_0`), both discrete trajectories remain identical (`controlViabilityTraj` equals `careViabilityTraj` for all `t <= T`). Static or low-strain observation cannot distinguish them.
2. **Exact Critical-Strain Ordering & Separating Band (`s ∈ (sCritCtrl, sCritCare)`):** Dependency-enforcing coupling crosses the viability/escape failure threshold strictly earlier than autonomy-preserving coupling (`s_0 < sCritCtrl < sCritCare`, defined by `controlCriticalStrain` and `careCriticalStrain`), with closed-form separation gap `sCritCare - sCritCtrl = (k_dep / (k_care + k_dep)) * (sCritCare - s_0) > 0`. Throughout the nonempty open band `(sCritCtrl, sCritCare)`, dependency-enforcing coupling has already crossed viability failure (`mCtrl s < M_fail`) while autonomy-preserving coupling remains strictly viable (`M_fail < mCare s`).
3. **Multi-Step Escape-Failure Separation:** Under sustained supra-threshold strain (`s_high > s_0`), dependency-enforcing coupling sits strictly below autonomy-preserving coupling at every step `t >= 1`; inside the critical sustainability window `k_care * s_high <= r_rec < k_care * s_high + k_dep * (s_high - s_0)`, autonomy-preserving coupling stays viable for all `t : ℕ` while dependency-enforcing coupling strictly breaches viability in finite steps `T` (mirrored non-invasively in Phase 7 `RP-4` archived internal reverse-probe cohort (`RP-1..RP-5`; independently demonstrated synthetically in `examples/reproduce_relic_synthetic_demos.py`), where punitive miss-loss control on identical `138,450`-coordinate positive-cone founder topology depresses `GO` support `-29.0%` and elevates routine `2M` antagonistic co-contraction waste `2.50×–2.87×`, rising under off-equilibrium pain perturbation to a `1.6470` gross/net tension ratio vs. `1.1393–1.1948` under covert and Care-First conditioning).

> **Editorial Scope Note:** The concrete narrative and diagnostic phenomenology of Care-in-Service-of-Harm (including the canonical Steel character study) is preserved intact in Book 3 (Relational Phenomenology) and Book 4 (Diagnostic & Governance Practice), where it illustrates this exact mathematical pooling-and-separation law.

---

## Chapter 1 Summary & Theorem Anchors

| Dynamical Result | Verified Formal Backing |
| :--- | :--- |
| Exact escape switch differential & co-option blocking all positive-cue recovery | `escape_switch_differential_exact`, `cooption_blocks_all_positive_cue_recovery` |
| Irreversible wear hysteresis & non-erasure of wear scars during quiescence | `irreversible_wear_hysteresis_after_cue_restore`, `hysteresis_restorative_push_lower_bound`, `forgetting_does_not_erase_wear_scar` |
| Two-timescale terrain sedimentation, extinction, Even-Order Rebound Trap & Morse-fold rebirth necessity | `edc_safe_sedimentation_corridor`, `edc_escape_extinction_hits_margin_zero`, `edc_linear_escape_no_interior_rebirth`, `edc_escape_rebirth_requires_morse_fold`, `terrain_sedimentation_permanent`, `r0_even_order_rebound_trap` |
| Append-only `2296/429` addiction wall, `39/28` Goldilocks window, `2.66×` bypass widening, `4.951×` quadratic rescue & Depth-$L$ nested-trap escape veto | `r17_append_only_impulsive_addiction_wall_iff`, `r17_quenched_shortcut_and_completion_gate_goldilocks_window_iff`, `r18_two_hop_linear_rehabilitation_bonus_xc_independent`, `r18_bypass_completion_gate_widens_goldilocks_window`, `r18_quadratic_shortcut_superlinear_rehabilitation_advantage`, `depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief` |
| Unique budget fold `b*`, comparative statics & endogenous `Ω` trap | `exists_unique_general_omega_flip_stock`, `general_omega_dominates_iff_le_bStar`, `general_bStar_strictMono_in_stress`, `general_endogenous_R_pay_cannot_escape_omega_trap` |
| Double Lock-In & dual-axis restoration necessity | `general_wear_induced_insolvency_forces_omega_entry`, `general_single_axis_budget_bailout_relapses_without_wear_repair`, `general_double_lock_in_dual_axis_restoration_necessity` |
| Strain-revealed Care vs. Control pooling & critical viability separation | `strain_revealed_care_vs_control_viability_separation`, `multi_step_care_vs_control_escape_failure_order` |
