# RELIC 2.0 — Book 2, Chapter 5: Functional Multiplexing, Saturation Masking, and Redundancy Cliffs

> **Status:** RELIC 2.0 Modernized Canon v2.3 (100% substrate-agnostic main spine).
> **Upstream Dependencies:** [Book 1 Unified Spec](../BOOK1_UNIFIED_SPEC.md) (`Ch 3–4, Ch 7, Ch 10`), [Book 5 Unified Spec v2.3](../book5/BOOK5_UNIFIED_SPEC.md), `Arche.Calculus.CausalEmergenceAndReadout`, `Theia.Steering.Part10`, `Theia.Steering.Part11`, `AtlasWhitebox.Attention.CascadedMultiHeadResilience`.
> **Legacy Lineage:** New One-Law & multi-pathway resilience spine integrating functional multiplexing, 2nd-order synthetic lethality, the Redundancy Cliff Paradox, shunt-contracted macro causal emergence, and simultaneous capacity plateaus into Book 2.

---

## 5.1 Functional Multiplexing and Selective Support Undercutting

In modular engineered artifacts, wires, registers, and control gates occupy disjoint coordinates. In self-assembled physical, biological, neural, and social networks governed by uniform local laws, **a single physical coordinate simultaneously serves distinct algebraic roles across overlapping functional units** — acting, for example, as a *paired memory core* inside Unit `0` while serving as *peripheral support* or a *transfer factor* inside Unit `1` (`Book 5 Unified Spec §3.3, §6.2`).

Functional multiplexing creates an asymmetric vulnerability law that holds uniformly from 11-coordinate circuits to multi-agent alliances:

1. **Calcification Without Large Weights:** Even when every coupling has uniform unit weight (`w_e = 1.0`), triadic saturation pins a settled core against the `±1` boundary rail. Applying a direct opposing shock (`0.9`) to **any** coordinate inside a pinned unit's core (`5/5` coordinates) rebounds `100%` — direct head-on assault fails.
2. **Asymmetric Peripheral Support Undercutting:** Because the pinned core relies on a shared peripheral support coordinate (`Site 3` in the canonical 11-site witness), gently softening or severing that shared support drops the targeted core's internal loop gain below the self-sustaining threshold (`0.5625 < 1`), collapsing the targeted core cleanly to `0` (`quiet`) **without ever challenging the core directly**, while leaving the overlapping unit whose paired core occupies that coordinate intact during launch perturbations.

This is the dynamical micro-mechanism behind Chapter 4's high-dimensional flanking (`Ch 4 §4.5`) and Chapter 2's external-amplitude core shielding (`Ch 2 §2.3`): dense saturation-pinned cores resist direct head-on force yet yield cleanly to orthogonal undercutting of their quiet peripheral supports.

---

## 5.2 First-Order Saturation Masking and Second-Order Synthetic Lethality

When two or more functional units feed redundant saturating drive into a shared coordinate, a far deeper observability hazard emerges: **first-order single-variable knockouts become mathematically blind**.

Consider a shared coordinate receiving two saturated supporting wings (`theia_secondOrderMobius_redundantWings_neg`, `theia_secondOrderMobius_conjunction_pos`, `theia_secondOrderMobius_separates_conjunctionFromRedundantWings`):
- Removing Unit `0`'s incoming wing alone leaves the remaining wing above saturation, producing **`0.0` trajectory difference across every coordinate and every time step**.
- Removing Unit `1`'s incoming wing alone likewise produces **`0.0` trajectory difference across every coordinate and every time step**.
- Removing **both** wings simultaneously collapses the shared coordinate and both coupled functional units to `0` (**second-order Möbius interaction = `joint - single_0 - single_1 + intact = 1.0`**; `25.2%` of dual-passing overlapping pairs in `Book 5 Unified Spec §3.3`).

| Interaction Type | First-Order Single Omission | Second-Order Möbius Contrast | Dynamical Signature |
| :--- | :--- | :--- | :--- |
| **Multiplicative Conjunction (`Order-2/3`)** | Drops output immediately | Strictly positive (`> 0`, `theia_secondOrderMobius_conjunction_pos`) | Both factors strictly necessary; single-point failure visible at first order. |
| **Saturation-Masked Redundant Wings** | **Exact `0.0` diff** for each wing alone | Strictly negative (`< 0`, `theia_secondOrderMobius_redundantWings_neg`) | **Synthetic lethality:** invisible to every single-factor ablation until joint loss triggers total collapse. |

**Auditing Consequence & Reference-Free 3rd-Order Möbius Forensics (`r42_three_way_inclusion_exclusion_mobius_trojan_isolation`, `r42_positive_cone_unhideable_conjunction_target_jump_lower_bound`, `r42_surgical_pure_shunt_patch_exact_zero_clean_collateral`):** Any verification protocol that relies strictly on first-order single-component ablations or local partial derivatives systematically certifies doubly-insulated dependencies as "unused" right up to catastrophic joint collapse. Exact causal auditing requires higher-order Möbius contrasts alongside first-order cohort removal (`theia_divisiveFanClosure_and_exactCohortRemovalIdentity`). Ascending one order higher, on pure positive-cone networks ($s_e \in \{0, +1\}$) where conjunctive `Order-3` backdoors cannot hide behind signed cancellation (`r42_signed_cancellation_backdoor_stealth_vs_unmasked_ignition`), an **8-point 3rd-order Möbius inclusion-exclusion scan** ($\Delta_3 S$ over $\{0, p\}^3$ probe cubes) annihilates every `Order-1`, `Order-2`, repeated-factor, and off-support background term to **exact `0.0`** — isolating `3`-factor conjunctive triggers with `0` false positives and `0` false negatives **without a clean reference model**, and allowing a single surgical `Order-3` pure-denominator shunt to neutralize the trigger with **exact `0.0` clean-input collateral** (contrasted against `r42_coarse_order1_shunt_collateral_floor_vs_surgical_zero`; confirmed non-invasively in Phase 7 `RP-2` archived internal reverse-probe cohort (`RP-1..RP-5`; independently demonstrated synthetically in `examples/reproduce_relic_synthetic_demos.py`), exposing `60.32%–100.0%` $\Delta_2 < 0$ saturation-masked redundant pairs across positive-cone deliberation and `138,450`-coordinate embodied seams while 8-point $\Delta_3$ recovers `2/2` planted `Order-3` conjunctions across `20` triples at `0` FP / `0` FN).

---

## 5.3 The Redundancy Cliff Paradox and Lower-Layer Early Warning

Scaling saturation masking from two overlapping wings to parallel multi-pathway architectures and multi-layer cascades exposes a universal trade-off formalized in `CascadedMultiHeadResilience.lean` (**the Redundancy Cliff Paradox**):

### 5.3.1 Wider Silent Corridors Buy Steeper Terminal Cliffs

Adding parallel backup pathways (`K` units) or cascading sequential stages (`L` layers) improves nominal resilience in one dimension while actively degrading warning time in another:

1. **Multiplicative / Exponential Expansion of the Silent Corridor (`cascadedBudget_gt_single_head`, `cascadedHorizon_multiplicative_expansion`, `cascadedHorizon_uniform_exponential`, `parallelAdditiveLogit_horizon_exponential_expansion`, `backup_heads_strictly_widen_silent_corridor`):** Redundant backup pathways mask upstream erosion behind flat top-level output, pushing the apparent failure horizon outward multiplicatively/exponentially and creating a long silent corridor where top-level metrics show zero degradation.
2. **Linear-in-Width and Exponential-in-Depth Cliff Steepening (`parallel_margin_saturation_slope_exact`, `poe_cliff_saturation_slope_and_plunge`, `cascaded_depth_exponential_cliff_slope`):** Once upstream erosion finally exhausts the backup margin, the collapse slope steepens **linearly** in parallel redundancy width (`-K / 4` in parallel saturation / product-of-experts odds `postSoftmaxPoEBudget_eq_odds_product`) and **exponentially** in cascade depth (`g^L`, `cascadeGainStep_hasDerivAt_half`).
3. **Redundancy Cliff Paradox Capstone & Coded Syndrome-Aliasing Cliffs (`redundancy_cliff_paradox_capstone`, `r44_clean_codeword_zero_flip_disturbance_on_hypergraph`, `r44_hamming74_exhaustive_128_single_error_exact_recovery`, `r44_hamming74_two_bit_error_syndrome_aliasing_converse`, `r44_hamming74_quadratic_block_error_bound_and_rate_advantage`):** The exact structural redundancy that buys a wider zero-drift operating corridor **simultaneously guarantees a sharper, less-recoverable cliff** when the corridor ends — illustrated sharply in pure-excitatory coding theory (`R44`), where upgrading `1/3`-rate `2`-of-`3` replication to a `[7, 4, 3]` Hamming parity-check syndrome decoder (`4/7` rate, `0` signed XOR gates, `0.0` clean-codeword read-disturb) heals `128/128` `0/1`-bit faults with quadratic block-error suppression $P_{\mathrm{fail}} \le 21 p^2$, while any `2`-bit simultaneous fault crosses the $d_{\min} = 3$ sphere-packing boundary and deterministically aliases onto a distinct distance-`3` codeword (`0/336` recovery).

### 5.3.2 Lower-Layer Saturation Lockout and Strict Early-Warning Ordering

Because top-level output stays pinned right up to the cliff edge, **monitoring final outputs or aggregate ballots is provably too late**:

- **Lower-Layer Lockout While Cascade Appears Intact (`lower_head_omega_lockout_while_cascade_accessible`):** Individual upstream pathways enter saturation lockout (`Ω`-capture) strictly while the composite cascade still appears fully functional at its output.
- **Strict Early-Warning Monitoring Order (`early_warning_lower_layer_monitoring_order`, `early_warning_parallel_additive_logit_order`, `exists_early_warning_context_length`):** Across escalating load or context dilution, lower-layer capture precedes top-layer capture, which precedes observable cascade failure:

  $$T_{\mathrm{cap}}^{(1)} \;<\; T_{\mathrm{cap}}^{(L)} \;<\; T_{\mathrm{fail}}^{(L)}.$$

**Design Law:** Durable early warning across any redundant system (circuit, neural cascade, supply chain, or institutional federation) must instrument **lower-layer saturation margins** rather than top-level outputs.

---

## 5.4 Shunt-Contracted Macro Causal Emergence and Non-Monotone Leverage

When does a high-dimensional multiplexed substrate legitimately admit a simpler, lossless macroscopic description — and when does adding capacity paradoxically shift who holds causal control?

### 5.4.1 Zero-Defect Macro Causal Emergence via Pure-Denominator Shunting
A coarse-grained macro partition `q` is causally exact (trajectory-semiconjugate) if and only if micro-states inside each fiber produce identical macro transitions (`theia_equitableQuotient_stepSemiconjugacy`, `theia_equitableQuotient_trajectorySemiconjugacy`, `theia_multiWing_degeneracyCollapse_zeroDefect_emergence`). Any intra-fiber leakage breaks semiconjugacy and forces refinement (`theia_ol1Step_fiberLeakage_blocksSemiconjugacy`, `theia_ol1Step_fiberLeakage_cegarSplits`).

In a divisive soft-threshold medium, however, **pure-denominator shunting manufactures zero-defect macro emergence dynamically**:
- Raising `s_e = 0` denominator load strictly contracts intra-fiber micro-variation inversely with `g_L + |u_i| + g D_i` (`theia_ol1Target_shuntContracted_perturbation`, `theia_ol1Step_shuntContracted_fiberPerturbation`, `theia_pureShunt_strictlyContracts_leakageCeiling`).
- Once contracted micro-chatter falls inside `[-τ, τ]`, Lipschitz soft shrinkage annihilates it to **exact `0`** (`theia_shrinkTau_deadzone_absorbsMicroNoise`, `theia_shrinkTau_lipschitz_and_deadzoneNoiseAbsorption`), locking macroscopic dynamics onto an exact zero-defect quotient.

### 5.4.2 Breaking Clone Collapse Without Bias & Non-Monotone Leverage
As established in Book 1 `Ch 9` and Book 2 `Ch 3`, stamping identical sub-modules over purely shared inputs collapses all copies onto a single rank-1 trajectory (`ol4_clonedColumns_collapse_allTime`). Achieving genuine multi-dimensional capacity from deterministic zero birth (`z(0) = 0`) without smuggling privileged index bias requires **permutation-equivariant combinatorial block incidence** (`theia_blockIncidence_portPermEquivariance`, `theia_blockIncidence_injective_breaksAllClones`, `theia_blockIncidence_twoDesign_universalPairCoincidence`), guaranteeing `0` cloned pairs at step `1` and `100%` pairwise coincidence coverage.

Across both multiplexed graphs and multi-agent coalitions (`Ch 6 §6.4`), **widening redundant pathways or loosening activation rules is strictly non-monotone in causal leverage**: adding a redundant support wing drops first-order leverage from `1.0` to `0.0` while transferring `100%` of control to a second-order cliff, and loosening cross-bloc winning rules transfers Shapley pivotality away from the apparent beneficiary (`Book 5 Unified Spec §7.4`).

---

## 5.5 Stream Compounding vs. Simultaneous Capacity Plateaus

Under continuous, unbroken environmental streams (`Book 5 Unified Spec §3.2`), multiplexing produces a sharp separation between **lifetime turnover** and **simultaneous readable capacity**:

1. **History Compounds Capability (`2.38×`):** Retained internal states convert passive terminal coordinates into active gating coordinates, enabling more new multi-hop transmission pathways than they obstruct.
2. **Turnover ≠ Simultaneous Repertoire:** In a fixed-size graph, cumulative lifetime pathways grow indefinitely while simultaneously-readable pathways hit a hard plateau. Simply partitioning a fixed coupling budget into rigid porous compartments increases *lifetime turnover* while **strictly lowering** simultaneous capacity.
3. **Escaping the Capacity Plateau:** Raising simultaneous capacity requires either **zero-drag dormant frontier recruitment** (`chartAtlas_dormantTerritory_exactZero_and_zeroDrag`, `chartAtlas_overflowRupture_recruitsFrontier_vs_quenchedAsleep`) or **congested-hub bypass budding** (sprouting local detours around traffic-saturated hubs, lifting simultaneous retained pathways nearly `2×` over matched static random wiring).

---

## Chapter 5 Summary & Theorem Anchors

| Dynamical Result | Verified Formal Backing |
| :--- | :--- |
| 1st-order saturation masking vs. 2nd-order synthetic lethality (`Möbius` sign split) & 8-point 3rd-order reference-free Möbius backdoor isolation | `theia_secondOrderMobius_redundantWings_neg`, `theia_secondOrderMobius_conjunction_pos`, `theia_secondOrderMobius_separates_conjunctionFromRedundantWings`, `r42_positive_cone_unhideable_conjunction_target_jump_lower_bound`, `r42_three_way_inclusion_exclusion_mobius_trojan_isolation`, `r42_surgical_pure_shunt_patch_exact_zero_clean_collateral`, `r42_coarse_order1_shunt_collateral_floor_vs_surgical_zero` |
| Redundancy Cliff Paradox (wider silent corridor ↔ `-K/4` & `g^L` steeper collapse cliff & `[7,4,3]` Hamming `d_min = 3` syndrome-aliasing cliff) | `backup_heads_strictly_widen_silent_corridor`, `cascadedHorizon_multiplicative_expansion`, `parallel_margin_saturation_slope_exact`, `poe_cliff_saturation_slope_and_plunge`, `cascaded_depth_exponential_cliff_slope`, `redundancy_cliff_paradox_capstone`, `r44_clean_codeword_zero_flip_disturbance_on_hypergraph`, `r44_hamming74_exhaustive_128_single_error_exact_recovery`, `r44_hamming74_two_bit_error_syndrome_aliasing_converse`, `r44_hamming74_quadratic_block_error_bound_and_rate_advantage` |
| Lower-layer lockout & strict early-warning ordering (`T_cap^(1) < T_cap^(L) < T_fail^(L)`) | `lower_head_omega_lockout_while_cascade_accessible`, `early_warning_lower_layer_monitoring_order`, `early_warning_parallel_additive_logit_order`, `exists_early_warning_context_length` |
| Shunt-contracted zero-defect macro causal emergence & fiber-leakage splitting | `theia_equitableQuotient_trajectorySemiconjugacy`, `theia_ol1Step_fiberLeakage_blocksSemiconjugacy`, `theia_pureShunt_strictlyContracts_leakageCeiling`, `theia_shrinkTau_deadzone_absorbsMicroNoise` |
| Equivariant block designs breaking clone collapse without innate bias | `theia_blockIncidence_portPermEquivariance`, `theia_blockIncidence_injective_breaksAllClones`, `theia_blockIncidence_twoDesign_universalPairCoincidence` |
| Dormant frontier recruitment escaping fixed-capacity plateaus | `chartAtlas_dormantTerritory_exactZero_and_zeroDrag`, `chartAtlas_overflowRupture_recruitsFrontier_vs_quenchedAsleep` |
