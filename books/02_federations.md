# `RELIC 2.0` — Chapter 2: Modern Federations & Institutional Epistemics

> **Provenance:** Modernized, Lean-4-anchored, and experimentally adjudicated successor to RELIC 1.0 Book 1 Chapter 9 (`B1.C9`), Book 3 Chapters 6–9 (`B3.C6–C9`), and Book 4 Chapter 19 (`B4.C19`).
>
> **Verification Anchors:**
> - **Lean 4 (`0 sorry`, 3 standard axioms):** `Relic.FederationModern`, `EconomicNetworks.SelfReference.FederationSheafEpistemics`
> - **Public Executable Instrument (`-I -P -B -O`):** `relic_lenses.federation_lens` & `relic_lenses.relic_cross_field_cert` (with independent synthetic demonstrations in `examples/reproduce_relic_synthetic_demos.py`)
> - **Historical Cohort Provenance:** Internal Phase-2 federation receipts (`FED-1..FED-3`) are archived outside the public wheel and independently demonstrated synthetically in `SYN-FED`.

---

## §1. Ontology & The `N = 2` vs. `N ≥ 3` Resolution (`B1C9-B03`, `REPAIRED`)

### What Was Repaired From RELIC 1.0
RELIC 1.0 simultaneously admitted 2-member Federations (`B1C9-C07`) while claiming all three closure objects first become non-trivial at `N ≥ 3` (`B1C9-B03`), and lacked a quantitative test separating genuine collective transitions $\delta_F$ from additive sums or common-cause coincidences.

### The Modern `2.0` Split (Lean-Proved & Live-Verified)
A Federation adds **zero `N+1` phantom substrate**; its entity reading rests on two cleanly separated cardinality thresholds:
1. **`N = 2` Minimal Conditioned Collective Transition Bar (`mobiusInteraction2_additive_zero`, `n2_conditioned_interaction_separates_additive`):**
   For any 2-agent outcome $Y : \text{Bool} \times \text{Bool} \to \mathbb{R}$, every additive aggregation $Y(a,b) = f(a) + g(b)$ and every unilateral/common-cause process has **exact `0`** order-2 Möbius interaction excess:
   $$\Delta_{\text{int}}(Y) = Y(1,1) - Y(1,0) - Y(0,1) + Y(0,0) = 0.$$
   A genuine conditioned collective transition $\delta_F$ requires $\Delta_{\text{int}}(Y) \neq 0$ (both members counterfactually conditioning the joint outcome). **Live witness (`FED-2`):** On `tipping_point_stag`, counterfactual pay evaluation yielded `Delta_int = -0.0096 ≠ 0` (`GENUINE_CONDITIONED_FEDERATION`) — revealing *negative competitive interference* rather than positive synergy, empirically confirming `B1C9-C07` that conditioned collective coupling is a structural existence bar, **not** a health or cooperation verdict!
2. **`N = 3` First Pairwise-vs-Joint `FD1` Gap (`n3_pairwise_satisfiable_jointly_infeasible`):**
   Three members is the **exact minimum cardinality** at which every pair $(i, j)$ can be locally compatible (`x i ≠ x j` over `Bool`) while NO global section `x : Fin 3 → Bool` satisfies all edges jointly (`∀ x, ¬(x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0)`), and where cyclic sheaf cohomology $\dim H^1 > 0$ first arises.

---

## §2. Cellular Sheaf Epistemics: `FD1` Coherence vs. External `V_F` Truth (`B1C9-C09`, `B1C9-C25..C27`, `CONFIRMED / REPAIRED`)

Representing $N$ members' local belief vectors $b_i$ on overlapping query masks via the exact cellular-sheaf coboundary $\delta_0$ (`FederationSheafEpistemics.lean`, `federation_lens.py`) gives exact $L^2$ Hodge decomposition $\omega = \delta_0 \phi^* + h$ (`pythagorean_err < 1e-17`, `adjoint_residual < 1e-16` on live `N = 3` organisms) and strictly separates four collective regimes:

1. **Collective Hallucination (`fd1_coherence_independent_of_vf_truth`):** Unanimous wrong beliefs ($b_i = -\text{gt}$ for $\text{gt} \neq 0$) satisfy exact `0` internal `FD1` disagreement ($\forall i, j,\; b_i - b_j = 0$) while incurring $2|\text{gt}| > 0$ external `V_F` error. Internal coherence NEVER certifies territory truth.
2. **Universal Shared Blind-Spot Floor (`shared_blind_spot_universal_floor`):** On any coordinate invisible to all $N$ members, EVERY weighted member aggregation incurs unavoidable error $|\text{gt}| > 0$.
3. **Strict 3rd-Chart Coverage Rescue vs. Calibration Limit (`third_chart_strict_blind_spot_rescue`, `redundant_third_chart_no_rescue`, Live `FED-3`):**
   - Three overlapping partial-observability charts (`threeChartOverlapMask`: `[1,1,0,0]`, `[1,0,1,0]`, `[1,0,0,1]`) close every dyadic blind spot (`1 → 0`), whereas a duplicated 3rd chart closes `0`.
   - **Live Zero-Shortcut Emergence (`FED-3`):** Raising 3 blind scouts (`W_enc_soc = 0`) in overlapping sectors produced **exact `threeChartOverlapMask` column norms directly from raw weights** (`[0.454, 0.445, 0, 0]`, `[0.567, 0, 0.555, 0]`, `[0.511, 0, 0, 0.501]`), closing every dyadic blind spot (`1 → 0`, `strict_third_chart_coverage_rescue = true`) — **while `strict_third_chart_accuracy_rescue = false`** because scouts carried miscalibrated valence magnitudes! Empirically confirms `B1C9-B07`: chart diversity is a *static coverage prerequisite*, not an automatic accuracy guarantee.
4. **Cutset Suppression Amplification (`hobs0` Precondition) & Condorcet Holonomy Floors (`cycle3_harmonic_energy_lower_bound`, `cycle3_cutset_zero_observed_nonzero_hidden`, `B1C9-C25`):**
   On a 3-cycle with unit cyclic disagreement ($\|h\|^2 = 3$), suppressing one edge lets the remaining two edges fit to exact `0` observed residual ($\phi = (0, 1, 2)$) while amplifying the hidden residual on the suppressed edge to **`9 = 3 × 3`** (`3×` blowup) — **strictly under the exact `hobs0` zero-observed-harmonic-projection precondition** (the observed residual must lie strictly in the coboundary image; when `hobs0` fails, `relic_lenses.certify_cutset_suppression` withholds the pure-cutset amplification bound as `bounded_incomplete`). In preference-aggregation holonomy, cyclic Condorcet margins obey both the general uniform Pinsker floor `8/225` (`SequenceOptim.Training.KLSoftmaxDuality.rps_uniform_pinsker_floor_exact`) and the sharper directed-cycle floor `1/18` (`SequenceOptim.Training.KLSoftmaxDuality.rps_directed_cycle_pinsker_floor_one_eighteenth`).

---

## §3. Non-Collapsible 5-Signal Governance Under Strain & `Ω_e` Depletion (`B4.C19`, `CONFIRMED`)

Weighted scalar voting cannot represent 5-signal governance (`FederationSheafEpistemics/GovernanceScalarizationAndBridge.lean`, `R2L-009`). Mapping each live organism's white-box state to the 5-signal alphabet (`stock_b ≤ 0.02 → unheardSilence`, `u_lat_norm ≤ 1e-4 → vacancy`, `slot_dread ≥ 0.05` or `net_valence ≤ -0.005 → dissent`, `net_valence ≥ 0.005 → endorse`, else `abstention`) demonstrated live in **`FED-1`**:
- **Unified Cooperative Federation:** `fd1_edge_disagreement_l2 = 0.0596`, signals `{f_A: endorse, f_B: abstention, f_C: endorse}` → **`enact`**.
- **Polarized Split-Experience Federation:** `fd1_edge_disagreement_l2` jumped **`4.08×`** (`0.2431`, exact energy `16.6×`), and because hazard depletion knocked `f_C` (`b = 0.0`) and `f_B` (`b = 0.0094`) onto the `Ω_e` floor, governance emitted `{f_A: abstention, f_B: unheardSilence, f_C: unheardSilence}` → **`deferSilence`** instead of rubber-stamping the remaining active survivor.

---

## §4. Ready for Carbon's Embodied Wave
`Federation-Lens` is now wired and verified ahead of Carbon's `EmbodiedCommonsWorld` (forward-cone visual partial observability + binaural audio + integrity stock `I` + conserved spatial matter), ready for live visual-cone collective hallucination, hearsay testimony (`W_com_hear`), and federation rupture audits on Day 1.
