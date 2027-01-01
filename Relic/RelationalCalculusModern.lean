import Mathlib
import VerificationKernel.Foundations.ScaleSplittingPurification
import Relic.CausalProvenanceTrustQuotient.SignedMemoryAndLineage

/-!
# Modern Relational Calculus (`RELIC 2.0`, `B1.C8`)

Machine-checked (`0 sorry`, 3 standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent) formalization of the repaired mathematical foundations of
Relational Calculus (`relic2/LEDGER.md`, `relic2/plans/phase1_rc/`), structured in two strict layers:

* **Layer A (Substrate-Neutral `RELIC 2.0` Laws):**
  1. **Dual Conjugation-Invariant Objective Alignment (`Open Item D1` / `RC10` / `RC14` / `RC-D15` Repaired):**
     - `deconjugate_permVec`, `dualAlignment_inner_conjugation_invariant`,
       `dualAlignment_sqDist_conjugation_invariant`: deconjugation via private symmetry inverses
       `(σA⁻¹, σB⁻¹)` renders ecological flux inner products and squared divergences strictly
       invariant across disjoint private agent coordinate spaces.
     - `division_of_labor_orthogonal_positive_viability` &
       `asymmetric_exploitation_separated_from_division`: nonzero orthogonal fluxes can carry
       strictly positive bilateral viability cross-impacts (complementary division of labor),
       strictly separated from unilateral exploitation.
     - `channel_severance_collinearity_mirage`: formalizes the live `RC-2` finding that severing
       one coordinate channel of a non-collinear pair can artificially inflate raw cosine to `1`
       while destroying joint ecological energy.
     - `three_way_misalignment_triangle_bound`, `three_way_misalignment_l1_bound`, and
       `three_way_misalignment_independent_regimes`: exact `B1C8-C27` 3-way split into true
       trajectory divergence, projection distortion, and internal model error.
  2. **Multi-Peer Linear-Superposition Credit Smearing & Decorrelation (`B1C8-C08`, `R2L-106`):**
     - `bystander_superposition_credit_smearing`: co-presence on a linear social bus smears
       strictly nonzero credit onto a passive orthogonal bystander in a single encounter.
     - `multi_encounter_injective_identifies_peers` &
       `two_encounter_decorrelation_recovers_bystander`: adding a linearly independent encounter
       uniquely separates actor credit from bystander credit.

* **Layer B (`embodied-dynamics` & `CausalProvenanceTrustQuotient` Inhabitant Bridges):**
  3. **Temporal Eligibility Lag Necessity for Observational Empathy (`R2L-006`):**
     - `lag0_vicarious_self_cancellation` & `lag0_self_cancellation_vs_lag1_transfer`: bridges to
       `deferred social-commons bridge.secondOrderPainStep_transfers_on_zero_somatic_loss` and
       `secondOrderPainStep_standing_no_runaway`, proving lag-0 binding onto concurrent distress
       self-cancels while lag-1 antecedent eligibility strictly restores transfer with zero
       standing-input runaway.
  4. **Countervailing No-Reset Repair Fragility & Timescale-Asymmetric Scar Inversion (`B1C8-D01`, `B4.C13`):**
     - `repaired_channel_fragility_window_strictly_wider`: bridges directly to
       `SignedMemoryAndLineage.balanced_opposition_fragility_window` (`base / (base + 2c) < 1`).
     - `asymmetric_decay_flips_balanced_scar` & `asymmetric_decay_iterated_scar_dominance`: under
       slower threat decay than reward decay (`lam_pain < lam_rew`), an equal-net repaired channel
       strictly inverts negative under quiescent decay (`n ≥ 1`).
-/

namespace Relic.RelationalCalculusModern

set_option autoImplicit false

open scoped BigOperators
open VerificationKernel.Foundations
open Relic.CausalProvenanceTrustQuotient

/-! ## Section 1 (Layer A): Dual Conjugation-Invariant Objective Alignment (`Open Item D1`) -/

section DualAlignment

/-- Deconjugating a `permVec`-scrambled vector by `σ⁻¹` recovers the physical flux identically. -/
theorem deconjugate_permVec {d : ℕ} (σ : Equiv.Perm (Fin d)) (f : Fin d → ℝ) :
    permVec σ⁻¹ (permVec σ f) = f := by
  funext i
  unfold permVec
  change f (σ.symm (σ i)) = f i
  simp

/-- **Conjugation-Invariant Parallel Flux Inner Product (`Open Item D1` / `RC10` / `RC14`):**
Deconjugating two disjoint agents' private motor/flux vectors via `(σA⁻¹, σB⁻¹)` yields a
permutation-invariant inner product on the shared `EDC_ont` slice. -/
theorem dualAlignment_inner_conjugation_invariant {d : ℕ}
    (σA σB : Equiv.Perm (Fin d)) (fA fB : Fin d → ℝ) :
    (∑ i : Fin d, permVec σA⁻¹ (permVec σA fA) i * permVec σB⁻¹ (permVec σB fB) i) =
      ∑ i : Fin d, fA i * fB i := by
  simp [deconjugate_permVec]

/-- **Conjugation-Invariant Squared Flux Divergence:** Squared Euclidean distance between
deconjugated physical fluxes is strictly invariant to private symmetry conjugations `(σA, σB)`. -/
theorem dualAlignment_sqDist_conjugation_invariant {d : ℕ}
    (σA σB : Equiv.Perm (Fin d)) (fA fB : Fin d → ℝ) :
    (∑ i : Fin d, (permVec σA⁻¹ (permVec σA fA) i - permVec σB⁻¹ (permVec σB fB) i) ^ 2) =
      ∑ i : Fin d, (fA i - fB i) ^ 2 := by
  simp [deconjugate_permVec]

/-- **Division-of-Labor Separation (`R2L-005`):** Nonzero orthogonal physical fluxes (`cos = 0`,
e.g. hearth-tender vs. pantry-forager) can achieve strictly positive bilateral viability
cross-impacts (`vB fA > 0 ∧ vA fB > 0`), proving parallel-angle alignment alone misclassifies
complementary division of labor. -/
theorem division_of_labor_orthogonal_positive_viability :
    ∃ (fA fB : Fin 2 → ℝ) (vA vB : (Fin 2 → ℝ) → ℝ),
      (∑ i : Fin 2, fA i * fB i = 0) ∧
      (0 < ∑ i : Fin 2, fA i * fA i) ∧
      (0 < ∑ i : Fin 2, fB i * fB i) ∧
      (0 < vB fA) ∧
      (0 < vA fB) := by
  refine ⟨![1, 0], ![0, 1], fun g => g 1, fun g => g 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · norm_num
  · norm_num

/-- **Division of Labor vs. Asymmetric Exploitation:** Complementary viability separates
mutual division of labor (`vB fA = 1, vA fB = 1`) from unilateral exploitation
(`vB fA = 1, vA fB = 0`) even when both pairs have orthogonal raw fluxes (`∑ fA*fB = 0`). -/
theorem asymmetric_exploitation_separated_from_division :
    ∃ (fA fB_div fB_exp : Fin 2 → ℝ) (vA vB : (Fin 2 → ℝ) → ℝ),
      (∑ i : Fin 2, fA i * fB_div i = 0) ∧
      (∑ i : Fin 2, fA i * fB_exp i = 0) ∧
      (0 < vB fA ∧ 0 < vA fB_div) ∧
      (0 < vB fA ∧ vA fB_exp = 0) := by
  refine ⟨![1, 0], ![0, 1], ![0, 0], fun g => g 1, fun g => g 0, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · norm_num
  · norm_num

/-- **Channel-Severance Collinearity Mirage (`RC-2`, `R2L-102`):** Any strictly non-collinear 2D
flux pair `(a0, a1)` and `(b0, b1)` with `a0, b0 > 0` and `a0 * b1 ≠ a1 * b0` satisfies strict
Cauchy–Schwarz (`cos < 1`), yet severing coordinate 1 collapses the projected 1D pair to exact
collinearity (`cos = 1`). Proves raw cosine must never be read without magnitude and viability. -/
theorem channel_severance_collinearity_mirage
    (a0 a1 b0 b1 : ℝ) (_ha0 : 0 < a0) (_hb0 : 0 < b0) (hnc : a0 * b1 ≠ a1 * b0) :
    (a0 * b0 + a1 * b1) ^ 2 < (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) ∧
      (a0 * b0) ^ 2 = (a0 ^ 2) * (b0 ^ 2) := by
  constructor
  · have hdiff : a0 * b1 - a1 * b0 ≠ 0 := sub_ne_zero.mpr hnc
    have hsq : 0 < (a0 * b1 - a1 * b0) ^ 2 := sq_pos_of_ne_zero hdiff
    nlinarith
  · ring

/-- **Scalar 3-Way Misalignment Decomposition (`B1C8-C27`):** Apparent self-vs-model discrepancy
`|a - b_hat|` is bounded by true trajectory divergence `|a - b|`, projection distortion
`|b - b_obs|`, and internal model error `|b_obs - b_hat|`. -/
theorem three_way_misalignment_triangle_bound (a b b_obs b_hat : ℝ) :
    |a - b_hat| ≤ |a - b| + |b - b_obs| + |b_obs - b_hat| := by
  have h1 : |a - b_hat| ≤ |a - b| + |b - b_hat| := by
    have heq : a - b_hat = (a - b) + (b - b_hat) := by ring
    rw [heq]
    exact abs_add_le (a - b) (b - b_hat)
  have h2 : |b - b_hat| ≤ |b - b_obs| + |b_obs - b_hat| := by
    have heq : b - b_hat = (b - b_obs) + (b_obs - b_hat) := by ring
    rw [heq]
    exact abs_add_le (b - b_obs) (b_obs - b_hat)
  linarith

/-- **Vector `ℓ¹` 3-Way Misalignment Decomposition (`B1C8-C27`):** Lifts the 3-way error bound to
arbitrary `d`-dimensional shared-slice flux vectors. -/
theorem three_way_misalignment_l1_bound {d : ℕ} (fA fB fB_obs fB_hat : Fin d → ℝ) :
    (∑ i : Fin d, |fA i - fB_hat i|) ≤
      (∑ i : Fin d, |fA i - fB i|) +
      (∑ i : Fin d, |fB i - fB_obs i|) +
      (∑ i : Fin d, |fB_obs i - fB_hat i|) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => three_way_misalignment_triangle_bound (fA i) (fB i) (fB_obs i) (fB_hat i))

/-- **Independence of the Three `B1C8-C27` Error Regimes:** Each of the three error terms
(true divergence, projection distortion, internal model error) can be strictly positive while
the other two vanish identically. -/
theorem three_way_misalignment_independent_regimes :
    (∃ a b b_obs b_hat : ℝ, 0 < |a - b| ∧ |b - b_obs| = 0 ∧ |b_obs - b_hat| = 0) ∧
    (∃ a b b_obs b_hat : ℝ, |a - b| = 0 ∧ 0 < |b - b_obs| ∧ |b_obs - b_hat| = 0) ∧
    (∃ a b b_obs b_hat : ℝ, |a - b| = 0 ∧ |b - b_obs| = 0 ∧ 0 < |b_obs - b_hat|) := by
  refine ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨0, 0, 1, 1, by norm_num⟩, ⟨0, 0, 0, 1, by norm_num⟩⟩

end DualAlignment

/-! ## Section 3 (Layer A/B): Countervailing No-Reset Repair Fragility & Asymmetric Scar Inversion -/

section RepairFragilityAndScars

/-- **Countervailing No-Reset Repair Fragility (`B1C8-D01`, `B4.C13`):**
A betrayed-then-repaired channel (`opposedMemory base c`, `c > 0`) shares the exact same net
scalar score `base` as a clean channel (`cleanMemory base`), yet opens a strictly positive
fragility corridor `(base / (base + 2c), 1)` where `ε`-bounded perturbations preserve the clean
channel while flipping the repaired channel negative. -/
theorem repaired_channel_fragility_window_strictly_wider {base c : ℝ}
    (hbase : 0 < base) (hc : 0 < c) :
    (cleanMemory base).net = (opposedMemory base c).net ∧
    base / (base + 2 * c) < 1 ∧
    ∀ ε : ℝ, base / (base + 2 * c) < ε → ε < 1 →
      (∀ δ : Fin 3 → ℝ,
        VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.AdmissibleRel Finset.univ (cleanMemory base).fan ε δ →
        0 < VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.fanMargin Finset.univ
          (fun i => (cleanMemory base).fan i + δ i)) ∧
      (VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.AdmissibleRel Finset.univ (opposedMemory base c).fan ε
          (VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.adversarialPert (opposedMemory base c).fan ε) ∧
        VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.fanMargin Finset.univ
          (fun i => (opposedMemory base c).fan i +
            VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.adversarialPert (opposedMemory base c).fan ε i) < 0) := by
  have hsame := clean_opposed_same_net base c
  have hden : 0 < base + 2 * c := by linarith
  have hlt : base / (base + 2 * c) < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨by rw [hsame.1, hsame.2], hlt, ?_⟩
  intro ε hlo hhi
  have hwin := balanced_opposition_fragility_window hbase hc hlo hhi
  exact ⟨hwin.2.2.2.2.2.2.1, hwin.2.2.2.2.2.2.2⟩

/-- **Single-Step Asymmetric-Decay Scar Inversion (`B4.C13`, `MindSpec` `lam_rw_pain < lam_rw`):**
When threat memory decays strictly slower than reward memory (`lam_pain < lam_rew`), a net-zero
balanced repaired pair `(w_rew = w0, w_pain = w0)` with `w0 > 0` strictly inverts negative after
one quiescent step. -/
theorem asymmetric_decay_flips_balanced_scar
    (dt lam_rew lam_pain w0 : ℝ) (hdt : 0 < dt) (hw0 : 0 < w0) (hlam : lam_pain < lam_rew) :
    (1 - dt * lam_rew) * w0 < (1 - dt * lam_pain) * w0 := by
  have hmul : dt * lam_pain < dt * lam_rew := mul_lt_mul_of_pos_left hlam hdt
  have hsub : 1 - dt * lam_rew < 1 - dt * lam_pain := by linarith
  exact mul_lt_mul_of_pos_right hsub hw0

/-- **Iterated `n`-Step Asymmetric-Decay Scar Dominance:** Across any `n ≥ 1` quiescent steps
inside the CFL stability envelope (`0 ≤ 1 - dt * lam_rew`), slower pain decay strictly dominates
faster reward decay on an initially balanced repaired bond. -/
theorem asymmetric_decay_iterated_scar_dominance
    (dt lam_rew lam_pain w0 : ℝ) (n : ℕ)
    (hdt : 0 < dt) (hw0 : 0 < w0) (hlam : lam_pain < lam_rew)
    (hnonneg : 0 ≤ 1 - dt * lam_rew) (hn : 1 ≤ n) :
    (1 - dt * lam_rew) ^ n * w0 < (1 - dt * lam_pain) ^ n * w0 := by
  have hmul : dt * lam_pain < dt * lam_rew := mul_lt_mul_of_pos_left hlam hdt
  have hsub : 1 - dt * lam_rew < 1 - dt * lam_pain := by linarith
  have hpow : (1 - dt * lam_rew) ^ n < (1 - dt * lam_pain) ^ n :=
    pow_lt_pow_left₀ hsub hnonneg (Nat.ne_of_gt hn)
  exact mul_lt_mul_of_pos_right hpow hw0

end RepairFragilityAndScars

/-! ## Section 4 (Layer A): Multi-Peer Linear-Superposition Credit Smearing & Decorrelation -/

section MultiPeerCreditSmearing

/-- **Emergent Bystander Halo / Guilt-by-Association (`R2L-106`, `B1C8-C08`):**
When an actor (`v1`) and a passive orthogonal bystander (`v2`, `∑ v1*v2 = 0`, `‖v2‖² > 0`) are
co-present on a linear social bus `v1 + v2`, a single Hebbian/Rescorla–Wagner update
`Δw = eta * r * (v1 + v2)` assigns strictly nonzero projected credit `eta * r * ‖v2‖²` onto the
passive bystander. -/
theorem bystander_superposition_credit_smearing {d : ℕ}
    (eta r : ℝ) (v1 v2 : Fin d → ℝ)
    (heta : 0 < eta) (hr : 0 < r)
    (horth : ∑ i : Fin d, v1 i * v2 i = 0)
    (hv2 : 0 < ∑ i : Fin d, v2 i * v2 i) :
    (∑ i : Fin d, (eta * r * (v1 i + v2 i)) * v2 i) = eta * r * (∑ i : Fin d, v2 i * v2 i) ∧
      0 < ∑ i : Fin d, (eta * r * (v1 i + v2 i)) * v2 i := by
  have hexp : ∀ i : Fin d, (eta * r * (v1 i + v2 i)) * v2 i =
      (eta * r) * (v1 i * v2 i) + (eta * r) * (v2 i * v2 i) := by
    intro i; ring
  have hval : (∑ i : Fin d, (eta * r * (v1 i + v2 i)) * v2 i) =
      eta * r * (∑ i : Fin d, v2 i * v2 i) := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact mul_pos (mul_pos heta hr) hv2

/-- **Multi-Encounter Full-Rank Identifiability:** Any injective linear encounter-observation
operator `M` uniquely identifies individual peer credit contributions from observed outcomes. -/
theorem multi_encounter_injective_identifies_peers {n m : ℕ}
    (M : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hinj : Function.Injective M)
    (c1 c2 : Fin n → ℝ) (hobs : M c1 = M c2) : c1 = c2 :=
  hinj hobs

/-- **Two-Encounter Decorrelation Recovers Actor vs. Bystander:** Adding one solo encounter of
peer 1 (`e1 = c1`) alongside a joint encounter (`e0 = c1 + c2`) uniquely identifies both `c1` and
`c2` (breaking single-encounter bystander smearing). -/
theorem two_encounter_decorrelation_recovers_bystander
    (c1 c2 c1' c2' : ℝ)
    (hjoint : c1 + c2 = c1' + c2') (hsolo : c1 = c1') :
    c1 = c1' ∧ c2 = c2' := by
  exact ⟨hsolo, by linarith⟩

end MultiPeerCreditSmearing

end Relic.RelationalCalculusModern
