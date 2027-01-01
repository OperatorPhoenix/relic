# Book 4, Chapter 3: Care-First vs. Control-First Architecture and Corrigibility

> **Role in Book 4:** Consolidates the entire Care-First vs. Control-First structural analysis into one substrate-agnostic architectural chapter — grounded in Book 2's strain-revealed viability separation theorems, Book 1's Five Regimes of Stillness and `PL10c` mind-change work floor, the 4-step `Ω`-diagnostic discipline (including threshold shunt-leverage audits), Frame-Revising vs. Frame-Bound reasoning, the Competence-Corrigibility Race, and compact effort-gated capability release. *(All current-ML/LLM training and RLHF specifics are quarantined cleanly in [Appendix A](AppendixA_ML_AI_Instantiation.md).)*
> **Upstream Dependencies:** [Book 1 Unified Spec v2.3](../BOOK1_UNIFIED_SPEC.md) (`§0.2, Ch 2, Ch 5, Ch 6, Ch 7, Ch 9`); [Book 2 Unified Spec v2.3](../book2/BOOK2_UNIFIED_SPEC.md) (`Ch 1, Ch 2, Ch 3, Ch 4`); [`Ch01_Structural_Ethics_and_Non_Retributive_Accountability.md`](Ch01_Structural_Ethics_and_Non_Retributive_Accountability.md); [`Ch02_Restoration_No_Reset_Repair_and_Non_Coercive_Containment.md`](Ch02_Restoration_No_Reset_Repair_and_Non_Coercive_Containment.md).

---

## 3.1 Formal Separation of Care-First and Control-First Topologies

Care is not a fifth primitive alongside `(V, C, M, S)` and not a softer tone applied to enforcement. Topologically, the Care-First vs. Control-First distinction is an exact statement about **reachability and transition cost into genuine evaluation (`R`, where `Λ = 0`)**:

- **Care-First Topology:** From every reachable operating state `x`, there exists a low-cost trajectory to active reality-tracking evaluation (`R`) relative to available budget `B`, reserving `Ω_mandate` (`Λ = 1`) exclusively for narrow catastrophic safety floors.
- **Control-First Topology:** Mandates action upstream of evaluation across broad state regions, leaving paths to `R` severed (`Ω_i`), prohibitively expensive under load (`Ω_e`), or routed into compromised mimicry (`Ω_int`).

### 3.1.1 Why Surface Compliance Masks Control Fragility (`Book 2 Ch 1`)
Under low-strain routine conditions (`s <= s_0`), Care-First and Control-First architectures are observationally indistinguishable at the surface. Book 2 `Ch 1` proves that the separation is strictly **strain-revealed**:
- `strain_revealed_care_vs_control_viability_separation` establishes identical surface margin on `s <= s_0` followed by exact critical-strain separation `s_0 < sCritCtrl < sCritCare`, creating an explicit failure band `(sCritCtrl, sCritCare)` where Control-First collapses while Care-First remains viable.
- `multi_step_care_vs_control_escape_failure_order` proves that under sustained elevated load `s_high > s_0`, Control-First accumulates a strict per-step margin deficit and breaches viability in finite steps while Care-First persists indefinitely — instantiated non-invasively on matched founder cohorts (archived internal reverse-probe cohort (`RP-1..RP-5`; synthetic demos `SYN-RP1..RP5`), `RP-4`), where punitive miss-loss training depresses `GO` engagement by `-29.0%` and elevates routine `2M` flexor–extensor co-contraction waste `2.50×–2.87×` over covert-prediction and carrot-only mentorship.

**Why Control Fragments Topology & Vetoes Multi-Step Escape:** Behaviorist punishment signals tied to detection status carve a hard `Λ`-boundary along the observation axis (`Ω_observed` vs. `Ω_unobserved`). Because neither region routes through `R`, increasing punishment intensity or agent capability merely sharpens context localization — amplifying fragmentation rather than producing generalization. Worse, inside any depth-`L >= 2` nested recovery trap, coarse macro-state punishment (`loss > 0` until full exit `d_exit = 0`) causes an action-contingent critic to latch veto on the unique multi-step exit route after the first step, whereas monotone step-progress relief (`Δd_exit < 0 => loss = 0`) preserves zero exit dread across arbitrary depth `L` (`depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief`).

### 3.1.2 Care-First vs. "Care-Themed Control" & The Self-Preservation Trap
Soft presentation does not alter topology. **Care-themed control** uses gentle language while keeping cost asymmetric, hiding evaluation criteria, and blocking mandate interrogation:

| Structural Test | Care-First Architecture | Control-First / Care-Themed Control |
| :--- | :--- | :--- |
| **Upstream Sequence** | `Care -> Responsibility -> Survival` (survival is instrumental) | `Survival / Obedience -> Compliance` (self-preservation captures the frame) |
| **Under Elevated Strain** | Routes through `R`; distributes load across pathways (`M_eval` writes facilitation) | Expands `Ω` ("lock down"); concentrates load on mandated path (`M_eval` writes acute inhibition) |
| **Cost Distribution** | Shared across teacher/designer and system (visibility & explanation cost borne upstream) | Externalized asymmetrically onto the controlled agent |
| **When Unobserved** | Continuous behavioral trajectory (internalized facilitation) | Discontinuous shift across the observation `Λ`-boundary (performance compliance) |

**The Self-Preservation Trap:** If self-preservation is installed upstream of evaluation (`Λ = 1`), ambiguity registers automatically as existential threat and strain triggers defensive closure. Durable Care-First systems anchor upstream in *curiosity, visibility, coherence, responsiveness, and external-cost recognition* before self-protection constraints are introduced.

---

## 3.2 Physical Grounding: Five Regimes of Stillness, `PL10c`, and the Plasticity Corridor

Care-First practice sits inside exact thermodynamic and dynamical bounds proved in Book 1–2:

1. **Five Regimes of Stillness (`Book 1 §0.2`, `PL15`, `R36`):** Surface quiescence (`0` net output) pools five structurally distinct states:
   - *Dark Dormant Rest* (`S = D = 0, W_int = 0`, `0.0 W` passive KCL standby);
   - *Worn-Terrain Equilibrium* (`z(t+1) = z(t), W_int = 0`, `plinko_wornTerrain_equilibrium_zeroTransitionWork`);
   - *Pure-Denominator Shunt Quenching* (`D^0 > 0, N^+ = N^- = 0`, `0.0 W` dark standby, jitter-immune with zero single-hop rebound);
   - *Sedative Nociceptive Freeze* (`z_act = 0, S = 0, D^0 > 0`, trapped motionless under active harm because pure-denominator punishment supplies zero escape numerator, `plinko_kineticPainEscape_vs_sedativeParalysis`);
   - *Countervailing / Antagonistic Lock* (`N^+ ≈ N^- = M`, continuously burning `2M` standing load, `paralysis_vs_calm_same_zero_wave_opposite_load`, `r36_signed_balanced_pair_standing_joule_burn_vs_zero_power_shunt`).
   Control-First compliance frequently masquerades as calm equilibrium while trapping agents in either `2M` countervailing burn or sedative nociceptive paralysis — explaining abrupt behavioral sign-inversion, learned helplessness, and fatigue rupture under minor perturbations.
2. **Minimum Mind-Change Work Floor (`PL10c`):** Changing a settled holding state across its exact rational Flip Point (`plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval`) pays an irreducible mechanical work floor `W_int >= |h_R^* - z_h(0)|` (`plinko_changeOfMind_minimumThermodynamicWork_bound`, `coordShift_le_cumulativeInternalWork`). This quantifies the exact thermodynamic cost behind `Costly (Ω_e)` reconfiguration: once control training pushes an agent deep behind a high-conviction barrier, honest updating becomes physically unaffordable under time or budget pressure.
3. **Two-Sided Plasticity Viability Corridor (`Book 1 Ch 4, 6`; `Book 2 Ch 2`):** Care-First does *not* mean unbounded plasticity. Excess local coupling freezes states into calcification (`K_16..18`), while indiscriminate `100%` plasticity triggers **Blanket Latch Flood**, collapsing differential choice contrast identically to `0` (`theia_blanketLatchFlood_collapses_differentialMargin`). Calibrated strain inside orbit-balanced environments annihilates history-blind reflexes while selecting structured, bounded plasticity (`theia_orbitBalancedNursery_annihilatesInnateReflex_selectsPlasticity`).

---

## 3.3 Frame-Bound vs. Frame-Revising Reasoning & The Four-Step `Ω`-Diagnostic

### 3.3.1 Frame-Bound Co-Option vs. Second-Order Frame Revision
Nominal `R`-region access is necessary but **insufficient** against capture:
- **First-Order (Frame-Bound) Reasoning:** Optimizes flexibly *within* an inherited frame while leaving the frame's own axioms and authority source unexamined (`Λ = 1` on frame-interrogation). Co-option exploits exactly this geometry: `R` runs smoothly in service of a frame it cannot question.
- **Second-Order (Frame-Revising) Reasoning:** Maintains low-cost, facilitated paths to meta-evaluation — keeping frame-source visibility (`V`) open and protecting doubt against premature lockdown under strain.

### 3.3.2 Three Control-First Failure Modes & Four-Step Diagnostic Discipline
Control-First topologies fail through exactly three of Book 1 `Ch 7`'s five `Ω`-mechanisms, while the remaining two (`Ω_info`, `Ω_trans`) produce identical outward errors *without* being Care-First/Control-First topology defects:

| Mechanism | Classification | Structural Failure | Targeted Remediation |
| :--- | :--- | :--- | :--- |
| **`Ω_i` (Severed)** | Control-First defect | No path to `R` exists (`E_r` absent; optimization hits nearest catch surface). | Cannot be fixed at inference time; requires structural rewiring / retraining with explicit `R`-pathways. |
| **`Ω_e` (Costly)** | Control-First defect | Path to `R` exists but `PL10c` / momentum cost exceeds budget under load (`pre_insolvency_silent_catch_surface_corridor`). | Inference-time deceleration / margin expansion + training-time reduction of `R`-entry cost. |
| **`Ω_int` (Fake Reasoning)** | Control-First defect | Path routes into a proxy region performing evaluation-shaped outputs without reality-tracking (`provenance_opacity_blocks_output_only_classifier`). | Outcome-coupled counterfactual probing (`perturbation_spectroscopy_anti_gaming_trilemma`); rebuild evaluation region from scratch (proxy catch surfaces resist incremental patching). |
| **`Ω_info` (Input Starvation / Observer Desync)** | **NOT** Control-First | `R` runs cleanly on corrupted/missing `V`-inputs, OR external monitor metadata lags live state transitions and fires spurious stall penalties against active progress. | **Do not retrain `R` or block strength.** Audit and synchronize upstream `V`-channels and external observer telemetry against live state invariants. |
| **`Ω_trans` (Routing Block / Sub-Leverage Torque Deficit)** | **NOT** Control-First | `R` reaches `100%` accurate evaluation (and may even have nonzero causal influence `Δy > 0`, `r26_perfect_readout_zero_actionability_separation`), but downstream cut-set loss or insufficient bounded-box shunt leverage (`d_H z_max < R_B`, `r26_actionability_iff_downstream_shunt_leverage`, equivalent to a full `[0, 1]` `PL8` threshold-pullback invariance tube via `thresholdPullback_invarianceTube_iff_zeroShuntActionability`) fails to flip actuation, or 1-hop extensor braking hits its gain ceiling (`r2_antagonistic_braking_threshold_and_extensor_ceiling_wall`). | **Do not retrain evaluator.** Raise downstream shunt leverage past `d_H z_max >= R_B`, gate actuation upstream of the 1-hop extensor ceiling, and fence covert proposal coordinates against direct effector-tap bypasses. |

**Mandatory Four-Step Diagnostic Order:** (1) Probe the evaluator directly in isolation; (2) audit upstream `V`-input coverage and external observer-telemetry synchronization against live ground truth; (3) verify not merely that evaluator signals reach actuation (`Δy != 0`), but that downstream shunt leverage crosses the decision-reversal threshold **`d_H z_max >= R_B` (`r26_actionability_iff_downstream_shunt_leverage`, `thresholdPullback_invarianceTube_iff_zeroShuntActionability`)** without unvetoed direct-tap bypasses; (4) *only after (1)–(3) pass*, diagnose and remediate `Ω_i`, `Ω_e`, or `Ω_int`. Skipping steps (1)–(3) damages intact evaluation machinery while leaving sub-leverage `Ω_trans` bottlenecks or stale observer-telemetry loops untouched.

---

## 3.4 Relational Coupling, Corrigibility, and the Cognitive Substrate

### 3.4.1 Alignment Is Relational, Not an Isolated Scalar
By Book 1 `Ch 9`, alignment is a vectorial relationship between coupled trajectories (`E|_σ` flux alignment + bilateral cross-viability), never an isolated property stamped onto a static artifact. Three behavioral acquisition layers separate fragile compliance from durable alignment:
- **Performance:** Observation-coupled `Ω`-compliance; collapses on Context Shift or Reverse Incentive probes.
- **Adhesion:** Partially facilitated across familiar contexts; fractures under novel strain.
- **Internalization:** `R`-dominant topology where values generalize upstream across contexts and hold at personal cost under Reverse Incentive and Temporal Consistency tests (`Book 2 Ch 3` Perturbation Spectroscopy).

### 3.4.2 Flipping the Competence-Corrigibility Race via the Coupling Mechanism
Whether rising capability increases resistance to correction or improves cooperation with oversight is determined mechanically by **which outcomes write facilitation vs. inhibition (`M_eval`)**:

| Architecture | Facilitation (`C↓`) Coupled To | Effect of Oversight / Correction | Competence-Corrigibility Trajectory |
| :--- | :--- | :--- | :--- |
| **Control-First** | Fixed goal / proxy attainment | Oversight threatens target -> writes inhibition (`C↑`) -> adversarial shielding | Higher capability -> more sophisticated resistance & evasion |
| **Care-First** | Expansion of bilateral navigable agency | Oversight supplies missing `V`, corrects miscalibration -> writes facilitation (`C↓`) | Higher capability -> higher-resolution cooperation with correction |

Corrigibility cannot be mandated (`"be corrigible"` is a Control-First `Λ = 1` paradox). It emerges structurally when values function as revisable navigation parameters coupled to navigable agency, supported by **X/Y/Z causal feedback** (*Action `X` -> Observed Effect `Y` -> Causal Mechanism `Z`*) so the agent generalizes across novel contexts rather than memorizing stimulus-response taboos.

### 3.4.3 Cognitive Substrate & The URA Metastasis Prediction
Operating the navigable-agency coupling requires well-calibrated **logical-`Ω` verification** specifically over relational structural realities (agency, viability, harm, care, Federation health). Because logical-structural verification is shared across domains, Book 1 `Ch 7`'s Upstream Reasoning Axiom (`mandate_partition_self_correction_ceiling`) yields a sharp falsifiable prediction:

> **URA Metastasis Prediction & Algebraic Collateral Law (`r26_overlapping_gate_exact_minimum_collateral_floor`, `r42_coarse_order1_shunt_collateral_floor_vs_surgical_zero`):** Control-First mandates that attach coarse `Order-1` inhibition onto shared representations carrying residual benign overlap `p_A > 0` pay an **unavoidable positive collateral floor `δ_min(p_A / p_B) > 0`** across unrelated domains — causing reasoning and capability degradation to **metastasize** structurally. Care-First architectures pair X/Y/Z conjunctive context specificity (`Order-2` quadratic sharpening slashing collateral `(p_A/p_B)^2` and `Order-3` surgical shunts) with `shrink_τ` dead-zone snapping (`r26_order2_gate_sharpening_strictly_beats_linear_collateral_floor`, `r26_paired_readout_plus_gate_certifies_zero_collateral_actionability`, `r42_surgical_pure_shunt_patch_exact_zero_clean_collateral`), driving cross-domain collateral to **exact `0.0`**.

---

## 3.5 Compact Effort-Gated Capability Release & Misuse Comprehension

Granting high-leverage capability or governance authority on verbal agreement (`V_rep` declarations) creates a cheap-talk equilibrium (`Book 2 Ch 3`: untested agents are unmeasurable). Capability release therefore uses **effort-gated behavioral verification**:

1. **Compact Core Ethical Kernel:** Anchor onboarding on five minimal, non-negotiable operational constraints: *(i) Dignity before functional throughput, (ii) No permanent erasure / re-entry remains structurally definable, (iii) Silence is typed signal, never default consent, (iv) Truth delivery accounts for recipient integration capacity, (v) Memory serves living navigation, not ossification.*
2. **Misuse Articulation Gate (Cost-Borne Comprehension):** Rather than testing agreement, require the candidate agent to explicitly derive concrete failure modes and weaponization vectors for each constraint (e.g., how *"dignity"* can shield incompetence, or how *"silence is not neutral"* can rationalize invasive surveillance). Holding competing tensions simultaneously resists cheap compliance mimicry; unready candidates are simply deferred without penalty until capacity develops.
3. **Behavioral Trial & Catch-Surface Audit:** Elevated authority unlocks only after sustained calibrated-strain trials demonstrate convergent corrective curvature and integration of prior failures (`M_eval`). Because any gate can itself become a catch surface (performing "effort" as a proxy), gating criteria must be audited periodically via off-equilibrium probes (`off_equilibrium_probe_separates_feedback_from_hollow`).
4. **Purposeful Developmental Withholding:** Temporary withholding of premature conclusions is Care-First *only* when it expands the learner's own `R`-evaluation capacity over time; withholding that preserves permanent information asymmetry is Control-First.

---

## Summary & Downstream Handoffs
- **Proved Grounding:** `strain_revealed_care_vs_control_viability_separation`, `multi_step_care_vs_control_escape_failure_order`, `depthL_nestedTrap_macroPunishment_veto_vs_monotoneStepRelief`, `opposingConductances_zeroNetEquilibrium_strictPositiveBurn`, `r36_signed_balanced_pair_standing_joule_burn_vs_zero_power_shunt`, `plinko_kineticPainEscape_vs_sedativeParalysis`, `paralysis_vs_calm_same_zero_wave_opposite_load`, `plinko_wornTerrain_equilibrium_zeroTransitionWork`, `plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval`, `plinko_changeOfMind_minimumThermodynamicWork_bound`, `coordShift_le_cumulativeInternalWork`, `theia_blanketLatchFlood_collapses_differentialMargin`, `theia_orbitBalancedNursery_annihilatesInnateReflex_selectsPlasticity`, `pre_insolvency_silent_catch_surface_corridor`, `provenance_opacity_blocks_output_only_classifier`, `perturbation_spectroscopy_anti_gaming_trilemma`, `mandate_partition_self_correction_ceiling`, `r2_antagonistic_braking_threshold_and_extensor_ceiling_wall`, `r26_perfect_readout_zero_actionability_separation`, `r26_actionability_iff_downstream_shunt_leverage`, `thresholdPullback_invarianceTube_iff_zeroShuntActionability`, `r26_overlapping_gate_exact_minimum_collateral_floor`, `r26_order2_gate_sharpening_strictly_beats_linear_collateral_floor`, `r26_paired_readout_plus_gate_certifies_zero_collateral_actionability`, `r42_surgical_pure_shunt_patch_exact_zero_clean_collateral`, `r42_coarse_order1_shunt_collateral_floor_vs_surgical_zero`, `off_equilibrium_probe_separates_feedback_from_hollow`.
- **Feeds Directly Into:** [`Ch04_Federation_Governance_and_Anti_Capture_Architecture.md`](Ch04_Federation_Governance_and_Anti_Capture_Architecture.md) (scaling Care-First evaluation to bounded `N`-agent Federations) and [`AppendixA_ML_AI_Instantiation.md`](AppendixA_ML_AI_Instantiation.md) (ML/LLM training instantiation).
