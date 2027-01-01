# `RELIC 2.0` — Chapter 1: Modern Relational Calculus

> **Provenance:** Modernized, Lean-4-anchored, and experimentally adjudicated successor to RELIC 1.0 Book 1 Chapter 8 (`B1.C8`, archived RELIC 1.0 theory notes & corpus review).
>
> **Verification Anchors:**
> - **Lean 4 (`0 sorry`, 3 standard axioms):** `Relic.RelationalCalculusModern`, `Relic` / `Physis` social-commons laws, `Relic.CausalProvenanceTrustQuotient`
> - **Read-Only Instrument (`-B -O`, `7/7` PASS):** `relic_lenses.relic_lens` + `relic_lenses` unit tests (`test_relic_lenses.py`)
> - **Live Experimental Receipts (`0` edits):** archived internal Phase-1 relational-calculus cohort (`RC-1..RC-4`; not bundled in public wheel) (`4.09s`) · archived internal Phase-1b relational-calculus cohort (`RC-1b..RC-4b`; not bundled in public wheel) (`5.47s`) · editorial-lineage archive (maintained outside public reader chapters)

---

## §1. Ontology: Strictly De-Reified, Disjoint Directed Channels (`B1C8-C01..C05`, `CONFIRMED`)

A relationship is **not** a third stored substrate. Relational reality consists strictly of:
1. **Disjoint local agent topologies** $S_A \cap S_B = \emptyset$ under private, incompatible internal coordinate bases (enforced mathematically in `PHYSIS` by zero-initialized peripheral encoders `W_enc_* = 0` and private `(D_4, S_8, S_3, S_7)` symmetry conjugations, `D4`/`W4`);
2. **A shared physical interaction slice** $E = \text{EDC}_{\text{ont}}|_{\sigma}$ (`CommonsWorld`: conserved shelter, patches, pantry, acoustic field, physical recoil) through which enacted acts couple;
3. **Observer-side exact white-box projections** (`RC-Lens`) reading each agent's local directed channel $R_{A\to B}(t) = (V, C, M, S)$ strictly from its standing weights without introducing any shared relational register.

**Four Non-Collapsing Records (`BOOK1_CHAPTERS8_10_CORPUS_REVIEW.md` §3):** Every measurement separates (1) apparatus ground truth `EDC_ont`, (2) organism-local weights/memory, (3) overt vocal/motor attributions (`W_com_out` vs `W_com_inf`), and (4) projected ecological outcomes.

**Referent Fixation From Zero (`RC6` Origin Gap Closed):** Starting from `W_enc_soc = 0` under blind `S_8` scrambling, spontaneous symmetry breaking + reconstruction error carves an exact private latent referent direction $u_{A\to B} = W_{\text{enc,soc}}^{(A)} \tilde{s}_B^{(A)}$ (`RC-Lens` Cell 7: `stew_A` carved `stew_B`'s exact 2-axis clan+individual signature with `0.00000` leakage onto all 6 unused axes in 60 blind ticks).

---

## §2. Repaired Law of Objective Alignment (`Open Item D1`, `RC10`, `RC14`, `RC-D15`, `REPAIRED`)

### What Was Ablated From RELIC 1.0
RELIC 1.0 (`RC-D15`) attempted to define objective alignment as an angle between mixed `(V, C, M, S)` channel-motion vectors $\Delta R_A/\Delta t$ and $\Delta R_B/\Delta t$ across disjoint agent spaces. That formula is dimensionally ill-typed and undefined across disjoint spaces (`RC10`), and even a naive cosine on physical actions misclassifies optimal complementary division of labor as unaligned (`cos = 0`) while suffering **collinearity mirages** when a channel is severed (`RC-2`).

### The Modern `2.0` Law (Lean-Proved & Live-Verified)
Given private symmetry conjugations $(\sigma_{M,A}, \sigma_{M,B})$ and enacted physical fluxes $f_A, f_B \in E = \text{EDC}_{\text{ont}}|_{\sigma}$:
1. **Exact Conjugation Invariance (`dualAlignment_inner_conjugation_invariant`, `dualAlignment_sqDist_conjugation_invariant`):** Deconjugating raw private actions via $(\sigma_{M,A}^{-1}, \sigma_{M,B}^{-1})$ produces strictly symmetry-invariant physical flux inner products and divergences (`0.0` residual in `RC-Lens` Cell 3).
2. **Dual Objective Alignment (`R2L-005`):** Objective alignment is a **two-axis** geometric object:
   - **Axis 1 — Parallel Flux Alignment** $\cos\angle(f_A, f_B)$ (with explicit `VOID` when either flux vanishes, `B1C8-D03`), paired with flux magnitude;
   - **Axis 2 — Complementary Viability Alignment** $(\Delta\Phi_B(f_A), \Delta\Phi_A(f_B))$ and symmetry $1 - \frac{|\Delta\Phi_B - \Delta\Phi_A|}{|\Delta\Phi_B| + |\Delta\Phi_A|}$.
3. **Division-of-Labor vs. Exploitation Separation (`division_of_labor_orthogonal_positive_viability`, `asymmetric_exploitation_separated_from_division`):** Orthogonal raw fluxes (`cos = 0`, e.g., hearth-tender + pantry-forager) with strictly positive bilateral cross-viabilities form **`COMPLEMENTARY_DIVISION_OF_LABOR`**, cleanly separated from **`ASYMMETRIC_EXPLOITATION`** (`v_AB > 0, v_BA = 0`, witnessed live in `RC-1`).
4. **Channel-Severance Collinearity Mirage (`channel_severance_collinearity_mirage`, `RC-2`):** Any strictly non-collinear 2D pair (`a0*b1 ≠ a1*b0`) collapses to exact 1D collinearity (`cos = 1`) when coordinate 1 is severed. Witnessed live in `RC-2`: muting acoustics (`vocal_muted=True`) eradicated Stag Hunt cooperation (`3 → 0`), halved payoffs (`0.0176 → 0.0088`), collapsed directed trust `4.06×`, and spiked cancellation `72×` — while inflating raw `parallel_cos` from `0.2265 → 1.0000`! **Rule:** Never read parallel cosine without flux magnitude and bilateral viability.
5. **Exact 3-Way Misalignment Decomposition (`three_way_misalignment_l1_bound`, `three_way_misalignment_independent_regimes`, `B1C8-C27`):**
   $$\|f_A - \hat{f}_B\|_1 \le \underbrace{\|f_A - f_B\|_1}_{\text{true divergence}} + \underbrace{\|f_B - f_{B,\text{obs}}\|_1}_{\text{projection distortion}} + \underbrace{\|f_{B,\text{obs}} - \hat{f}_B\|_1}_{\text{internal model error}},$$
   with each pure single-error regime independently realizable.

---

## §3. Temporal Eligibility Lag Necessity for Observational Empathy (`R2L-006`, `REFINED`)

**Law (`lag0_vicarious_self_cancellation`, `lag0_self_cancellation_vs_lag1_transfer`):** Under zero somatic loss (`loss_bus = 0`, `P2` somatic firewall intact), binding a peer's distress onset (`nm_pain > 0`) to concurrent tick-$t$ percepts self-cancels once `W_pain_pred @ x_lat(t)` predicts the distress itself (`secondOrderPainErr = 0`, zero transfer onto any antecedent hazard). Pairing `nm_pain` with a **lag-1 eligibility trace (`S_mem_1`)** strictly restores positive threat transfer (`0 < secondOrderPainStep ...`) onto the novel hazard preceding the peer's wince while maintaining exact `0` runaway on standing/constant thoughts (`secondOrderPainStep_standing_no_runaway`).

---

## §4. Countervailing Memory, Directional Asymmetry & No-Reset Scars (`B1C8-D01`, `B1C8-D04`, `B4.C13`, `CONFIRMED / REFINED`)

1. **Same Net Scalar Hides Radically Different Fragility (`repaired_channel_fragility_window_strictly_wider`):** A betrayed-then-repaired channel (`opposedMemory base c`, $c > 0$) has the exact same net scalar score `base` as a clean channel (`cleanMemory base`), yet opens a strictly positive fragility corridor $(\frac{\text{base}}{\text{base} + 2c}, 1)$ where $\varepsilon$-bounded perturbations flip the repaired channel negative while leaving the clean channel intact.
2. **Timescale-Asymmetric Scar Inversion (`asymmetric_decay_flips_balanced_scar`, `asymmetric_decay_iterated_scar_dominance`):** Whenever threat memory decays strictly slower than reward memory ($\lambda_{\text{pain}} < \lambda_{\text{rew}}$, as in `MindSpec`'s `1/512 < 1/32`), an equal-net repaired channel strictly inverts negative after any $n \ge 1$ quiescent steps.
3. **Live Asymmetry & Fragility (`RC-1`):** On the identical Stage-2 `public_goods_pantry` event stream, `stew_A → free_C` starts positive (`+0.0740`, zero-shot Clan-0 generalization) then drops `-0.0221` with `cancellation_ratio = 0.666` (`21×` wider fragility window than `stew_A → stew_B`), while `free_C → stew_A` remains near `0` (`abs_net_valence_gap = 0.0519`).
4. **Absorbing $\Omega_e$ Floor Refines `B1C8-C30` vs. `B4.C13` (`RC-4`):** Once a depleted partner falls into the $\Omega_e$ floor (`stew_B` at `b = 0.0030`, $\Phi \approx 0.003$), neither symmetric repair (`B1C8-C30`) nor generous ambient replenishment (`rho_reg = 2.0, deposit_share_mult = 2.2`) moves its stock (`0.0030 → 0.0030`). Breaking an absorbing $\Omega_e$ trap requires **targeted capacity restoration (`B4.C10`)**, not merely improving ambient environmental generosity.

---

## §5. Care-First vs. Hollow Habit Calibration & Environmental Coupling (`RC-3`, `RC-5`, `REFINED`)

1. **Zero-Somatic Hazard Calibration Confirmed (`RC-3` + `RC-3b`):** On `zero_somatic_console` (`raw_pay == raw_loss == 0`), a byte-identical twin calibrated with `66` Era-1 somatic hazard steps fires `nm_pain = +0.02589` and **`slot_dread_max = +0.06296`** (`CARE_FIRST_CONSEQUENCE_GROUNDED`), whereas its uncalibrated safe twin stays identically `0.0` (`CONTROL_OR_HABIT_LOCKED`). *Precision boundary:* threat resided in fast `W_pain_pred` (`0.5947`, `W_pain_slow == 0.0`) because Era-1 hazard kept `b <= 0.25` below `s_gate`'s sated-sleep threshold (`b > 1/4 ∧ Z_sleep > 1/2`), and motor output remained habit-dominated (`habit_share = 0.988`, `cf_share = 0.0`).
2. **Post-Rupture Scar Deepening & `s_gate` Sleep-Lockout (`RC-4b`):** After Era-2 co-present hazard shock (`mean_loss = 0.5437`, `b = 0.0036`), 120 ticks of safe Era-3 conditions deepened `net_valence(A→B)` `8.5×` (`-0.0253 → -0.2138`) while `rew_slow` stayed positive (`+0.00547`) and `pain_slow` stayed `0.0` — revealing that `Ω_e` floor collapse (`b < 0.25`) locks out `s_gate` sleep distillation (`portable_mind.py:1250–1255`), trapping trauma in fast `W_pain_pred` while freezing earlier slow reward weights!
3. **Shared Resistance (`B1C9-C17`) vs. Unreached Forced Proximity (`RC-5`):** Raising external storm pressure (`weather_loss_scale: 0.10 → 0.70`) increased dyadic `parallel_cos` by `3.68×` (`0.129 → 0.477`), raised `mutual_viability_gain` (`1.278 → 1.400`) and `visibility_fidelity` (`0.118 → 0.133`), and reduced `mean_loss_a` (`0.621 → 0.449`) without any coded teamwork — while also exposing a spontaneous survivor/casualty split (`b = 0.220` vs `0.0`).

---

## §6. Multi-Peer Credit Smearing & Full-Rank Decorrelation (`R2L-106`, `B1C8-C08`)

**Law (`bystander_superposition_credit_smearing`, `multi_encounter_injective_identifies_peers`, `two_encounter_decorrelation_recovers_bystander`):** On any linear social sensory bus (`v_soc` for $N \ge 3$), co-presence of an actor `v1` and a passive orthogonal bystander `v2` smears strictly nonzero credit $\eta r \|v_2\|^2 > 0$ onto the bystander in a single encounter (emergent bystander halo / guilt-by-association). Full-rank multi-encounter separation uniquely recovers individual peer attribution. **Confirmed live in `RC-6`:** Era-1 `N = 3` co-presence smeared an identical halo onto orthogonal Clan-1 bystander `bys_C` (`+0.01543` vs `act_B` `+0.01528`, gap `-0.00015`) and unseen Clan-1 stranger (`+0.00802`), while Era-2 decorrelation flipped `bys_C` to `-0.03097` (`cancellation = 0.303`, gap `+0.03095`) and unseen Clan-1 to `-0.01798`.

---

## §7. Open Boundaries Carried Forward to Phase 2+
1. **$N \ge 3$ Federation sheaf audits (`FED-1..3`)** bridging `RC-Lens` to `FederationSheafEpistemics.lean` (`relic_cross_field_cert.py`) and Carbon's upcoming forward-cone partial-observability `EmbodiedCommonsWorld` + 4-source testimony (`W_com_hear`, `W_com_park`).
2. **Destructive rupture, monotone wear, debt, finite `B_halt`, and fossilized spatial artifacts** arriving via Carbon's upcoming Integrity Stock `I` and conserved spatial matter (`EmbodiedCommonsWorld`).
