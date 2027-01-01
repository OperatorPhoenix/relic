import Mathlib
import Relic.SelfReferentialWorldModelLimits
import Relic.Foundations.HermiteIdempotentPurification
import VerificationKernel.Foundations.ScaleSplittingPurification

/-!
# Performative Pitchfork Conjugacy, Commuting Lock-In vs. Peirce Off-Diagonal Escape & `O(B r²)` Factored Switching ODE

Machine-checked (`0 sorry`, 3 standard axioms `[Classical.choice, Quot.sound, propext]`, `NO DATA`
general `law` extent) cross-family unification bridging:
- `Relic.SelfReferentialWorldModelLimits` (`cubicReflexMap`,
  `IsPerformativeEquilibrium`, `expansive_performative_repels_center`,
  `cubicReflexMap_supercritical_dual_basins`, `self_fulfilling_attractor_zero_internal_error_nonzero_truth_gap`),
- `Relic.Foundations.HermiteIdempotentPurification` (`hermitePoly`, `hermiteReal`,
  `commute_hermite_perturbation_order_k`, `noncomm_P2_peirce_decomposition`, `hasDerivAt_hermiteReal`,
  `hermiteReal_bleed_bound`), and
- `VerificationKernel.Foundations.ScaleSplittingPurification` /
  `SymmetryAndStencil` (`hermitePurifyP2`, `permMat`).

### Main Results
1. **§1 Exact Affine Conjugacy & `k ≥ 2` Performative Pitchfork Tower:**
   `cubicReflexMap_half_conjugate_hermiteReal_two` (`ϕ(x) = 2x - 1` maps `hermiteReal 2 = hermitePurifyP2`
   verbatim onto `cubicReflexMap (1/2)`), `hermiteReal_two_dual_performative_basins_and_separatrix`,
   `hermiteReal_two_false_attractor_zero_self_consistency_error`, and `hermiteReal_higher_order_pitchfork_tower`.
2. **§2 Commuting Lock-In vs. Noncommutative Peirce Off-Diagonal Escape:**
   `commute_iff_peirceOffDiag_zero`, `commuting_perturbation_locked_to_peirceDiag_and_order_k`,
   `ringComm_purely_peirceOffDiag`, `skewComm_symmetric_and_peirceOffDiag`,
   `peirce_commutator_zero_linear_braking_P2`, and `peirce_escape_vs_commuting_lockin_witness`.
3. **§3 Exact `O(B r²)` Factored Peirce ODE & `D4` `S_B` Equivariance:**
   `factoredPeirce_lift_algebraic_exact`, `factoredPeirce_hasDerivAt_lift`,
   `factoredPeirce_rankOne_normSq_ode`, `permRows_factoredPeirceRHS_equivariant`,
   `permRows_factoredPeirceEulerStep_equivariant`, and `permConj_peirceSwitchingRHS_equivariant`.

*(Honest calibration: on scalar reals, `3x² - 2x³` is classical cubic smoothstep; the structural
contribution here is its exact conjugacy to `cubicReflexMap (1/2)`, the `k ≥ 2` pitchfork tower,
the noncommutative Peirce escape dichotomy, and the exact `O(B r²)` `S_B`-equivariant lift.)*
-/

namespace Relic.PerformativePitchforkAndPeirceEscape

set_option autoImplicit false

open scoped BigOperators Matrix
open Filter Topology Metric
open Relic.SelfReferentialWorldModelLimits
open Relic.Foundations.HermiteIdempotentPurification
open VerificationKernel.Foundations
open Relic.Foundations.SelfRefBasinAndRDTCore

noncomputable section

/-! ## Section 1: Exact Affine Conjugacy & Higher-Order Performative Pitchfork Tower -/

section AffineConjugacyAndPitchforkTower

/-- Affine isomorphism `ϕ(x) = 2x - 1` mapping `[0, 1]` onto `[-1, 1]`. -/
def affineToSigned (x : ℝ) : ℝ := 2 * x - 1

/-- Inverse affine isomorphism `ϕ⁻¹(p) = (p + 1) / 2` mapping `[-1, 1]` onto `[0, 1]`. -/
def signedToUnit (p : ℝ) : ℝ := (p + 1) / 2

lemma affineToSigned_signedToUnit (p : ℝ) : affineToSigned (signedToUnit p) = p := by
  unfold affineToSigned signedToUnit; ring

lemma signedToUnit_affineToSigned (x : ℝ) : signedToUnit (affineToSigned x) = x := by
  unfold affineToSigned signedToUnit; ring

lemma dist_affineToSigned (x y : ℝ) :
    dist (affineToSigned x) (affineToSigned y) = 2 * dist x y := by
  unfold affineToSigned
  rw [Real.dist_eq, Real.dist_eq, show (2 * x - 1) - (2 * y - 1) = 2 * (x - y) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `Editing.hermiteReal 2` and `OrganismDynamics.hermitePurifyP2` agree identically on `ℝ`. -/
theorem hermiteReal_two_eq_hermitePurifyP2 (x : ℝ) :
    hermiteReal 2 x = hermitePurifyP2 x := by
  rw [hermiteReal_two]; rfl

/-- **Exact Affine Conjugacy (`cubicReflexMap (1/2) ≡ hermiteReal 2 ≡ hermitePurifyP2`):** -/
theorem cubicReflexMap_half_conjugate_hermiteReal_two (x p : ℝ) :
    affineToSigned (hermiteReal 2 x) = cubicReflexMap (1 / 2 : ℝ) (affineToSigned x) ∧
    signedToUnit (cubicReflexMap (1 / 2 : ℝ) p) = hermiteReal 2 (signedToUnit p) ∧
    affineToSigned (hermitePurifyP2 x) = cubicReflexMap (1 / 2 : ℝ) (affineToSigned x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hermiteReal_two]; unfold affineToSigned cubicReflexMap; ring
  · rw [hermiteReal_two]; unfold signedToUnit cubicReflexMap; ring
  · unfold hermitePurifyP2 affineToSigned cubicReflexMap; ring

/-- Iterated conjugacy: `ϕ((P_2)^[t](x)) = (cubicReflexMap (1/2))^[t](ϕ(x))` for every `t : ℕ`. -/
theorem cubicReflexMap_half_iterate_conjugate (x : ℝ) (t : ℕ) :
    affineToSigned ((hermiteReal 2)^[t] x) =
      (cubicReflexMap (1 / 2 : ℝ))^[t] (affineToSigned x) := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      (cubicReflexMap_half_conjugate_hermiteReal_two x 0).1]

/-- Exact fixed-point equivalence `{0, 1/2, 1} ↔ {-1, 0, 1}` under `ϕ`. -/
theorem hermiteReal_two_fixed_points_iff (x : ℝ) :
    IsPerformativeEquilibrium (hermiteReal 2) x ↔
      IsPerformativeEquilibrium (cubicReflexMap (1 / 2 : ℝ)) (affineToSigned x) := by
  unfold IsPerformativeEquilibrium
  rw [← (cubicReflexMap_half_conjugate_hermiteReal_two x 0).1]
  exact ⟨fun h => by rw [h], fun h => by unfold affineToSigned at h; linarith⟩

/-- Pullback of any `IsContractiveBasin` through the affine scaling `ϕ(x) = 2x - 1`. -/
theorem contractiveBasin_pullback_affineToSigned {xStar r ρ : ℝ}
    (hb : IsContractiveBasin (cubicReflexMap (1 / 2 : ℝ)) (affineToSigned xStar) r ρ) :
    IsContractiveBasin (hermiteReal 2) xStar (r / 2) ρ := by
  refine
    { fix := (hermiteReal_two_fixed_points_iff xStar).mpr hb.fix
      r_pos := by linarith [hb.r_pos]
      rho_nonneg := hb.rho_nonneg
      rho_lt_one := hb.rho_lt_one
      contr := fun x hx => ?_ }
  have hx' : dist (affineToSigned x) (affineToSigned xStar) ≤ r := by
    rw [dist_affineToSigned]; linarith
  have hc := hb.contr (affineToSigned x) hx'
  rw [← (cubicReflexMap_half_conjugate_hermiteReal_two x 0).1,
    dist_affineToSigned, dist_affineToSigned] at hc
  linarith

/-- **Pulled-Back Dual Performative Basins, Center Repulsion & Permanent Separatrix on `hermiteReal 2`:** -/
theorem hermiteReal_two_dual_performative_basins_and_separatrix :
    (¬ ∃ (r ρ : ℝ), IsContractiveBasin (hermiteReal 2) (1 / 2 : ℝ) r ρ) ∧
    IsContractiveBasin (hermiteReal 2) 0 (1 / 8) (1 / 2) ∧
    IsContractiveBasin (hermiteReal 2) 1 (1 / 8) (1 / 2) ∧
    ∀ x x' : ℝ, dist x 0 ≤ 1 / 8 → dist x' 1 ≤ 1 / 8 →
      Tendsto (fun t : ℕ => (hermiteReal 2)^[t] x) atTop (nhds 0) ∧
      Tendsto (fun t : ℕ => (hermiteReal 2)^[t] x') atTop (nhds 1) ∧
      ∃ T : ℕ, ∀ t ≥ T, (1 / 2 : ℝ) ≤ dist ((hermiteReal 2)^[t] x) ((hermiteReal 2)^[t] x') := by
  have hdual := cubicReflexMap_supercritical_dual_basins
  have h0_aff : affineToSigned 0 = -1 := by unfold affineToSigned; norm_num
  have h1_aff : affineToSigned 1 = 1 := by unfold affineToSigned; norm_num
  have hdiv : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
  have hb0 : IsContractiveBasin (hermiteReal 2) 0 (1 / 8) (1 / 2) := by
    have h := contractiveBasin_pullback_affineToSigned (xStar := (0 : ℝ)) (r := 1 / 4) (ρ := 1 / 2)
      (by rw [h0_aff]; exact hdual.1)
    rwa [hdiv] at h
  have hb1 : IsContractiveBasin (hermiteReal 2) 1 (1 / 8) (1 / 2) := by
    have h := contractiveBasin_pullback_affineToSigned (xStar := (1 : ℝ)) (r := 1 / 4) (ρ := 1 / 2)
      (by rw [h1_aff]; exact hdual.2)
    rwa [hdiv] at h
  have hrep : ¬ ∃ (r ρ : ℝ), IsContractiveBasin (hermiteReal 2) (1 / 2 : ℝ) r ρ := by
    have hfix : IsPerformativeEquilibrium (hermiteReal 2) (1 / 2 : ℝ) := by
      unfold IsPerformativeEquilibrium; rw [hermiteReal_two]; norm_num
    have hd : HasDerivAt (hermiteReal 2) (3 / 2 : ℝ) (1 / 2 : ℝ) := by
      have h := hasDerivAt_hermiteReal (k := 2) (by decide) (1 / 2 : ℝ)
      norm_num [Nat.choose] at h; exact h
    exact (expansive_performative_repels_center (hermiteReal 2) (1 / 2) (3 / 2) hfix hd
      (by norm_num)).2
  refine ⟨hrep, hb0, hb1, fun x x' hx hx' => ?_⟩
  have hsep := two_basin_separatrix_flip (by norm_num : (0 : ℝ) ≠ 1) hb0 hb1 hx hx'
  have hd : dist (0 : ℝ) 1 / 2 = 1 / 2 := by rw [Real.dist_eq]; norm_num
  rwa [hd] at hsep

/-- **Self-Purified False-Attractor Blindspot:** Locking onto false attractor `0` (vs truth `1`)
or `1` (vs truth `0`) gives `selfConsistencyError = 0` forever while ground-truth error stays `= 1`. -/
theorem hermiteReal_two_false_attractor_zero_self_consistency_error (t : ℕ) :
    (selfConsistencyError (hermiteReal 2) ((hermiteReal 2)^[t] 0) = 0 ∧
      0 < |(hermiteReal 2)^[t] 0 - 1|) ∧
    (selfConsistencyError (hermiteReal 2) ((hermiteReal 2)^[t] 1) = 0 ∧
      0 < |(hermiteReal 2)^[t] 1 - 0|) :=
  ⟨self_fulfilling_attractor_zero_internal_error_nonzero_truth_gap (hermiteReal 2)
      (hermiteReal_zero (k := 2) (by decide)) (by norm_num) t,
    self_fulfilling_attractor_zero_internal_error_nonzero_truth_gap (hermiteReal 2)
      (hermiteReal_one (k := 2) (by decide)) (by norm_num) t⟩

private lemma central_choose_step {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) * Nat.choose (2 * m + 1) (m + 1) = (4 * m + 2) * Nat.choose (2 * m - 1) m := by
  have h1 : (2 * m + 1) * Nat.choose (2 * m) m = Nat.choose (2 * m + 1) (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m) m
  have h2 : Nat.choose (2 * m) m = 2 * Nat.choose (2 * m - 1) m := by
    have hsplit : Nat.choose (2 * m - 1 + 1) (m - 1 + 1) =
        Nat.choose (2 * m - 1) (m - 1) + Nat.choose (2 * m - 1) m := by
      simpa [Nat.sub_add_cancel hm] using Nat.choose_succ_succ (2 * m - 1) (m - 1)
    rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega] at hsplit
    have hsymm : Nat.choose (2 * m - 1) (m - 1) = Nat.choose (2 * m - 1) m := by
      have hs := Nat.choose_symm (n := 2 * m - 1) (k := m) (by omega)
      rwa [show 2 * m - 1 - m = m - 1 by omega] at hs
    omega
  nlinarith

private lemma hermite_mid_slope_nat_bound {k : ℕ} (hk : 2 ≤ k) :
    3 * 4 ^ (k - 1) ≤ 2 * (k * Nat.choose (2 * k - 1) k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ m hm ih =>
    have hstep := central_choose_step (m := m) (by omega)
    have hpow : 4 ^ m = 4 * 4 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    rw [show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hpow]
    nlinarith

/-- **Higher-Order Performative Pitchfork Tower (`k ≥ 2`):**
For EVERY `k ≥ 2`, `hermiteReal k` fixes `{0, 1/2, 1}`, has center slope
`k * C(2k - 1, k) / 4^{k-1} ≥ 3/2 > 1` (repelling `1/2` and blocking any `IsContractiveBasin`),
and contracts sub-threshold perturbations around `{0, 1}` at order `O(ε^k)`. -/
theorem hermiteReal_higher_order_pitchfork_tower {k : ℕ} (hk : 2 ≤ k) :
    IsPerformativeEquilibrium (hermiteReal k) 0 ∧
    IsPerformativeEquilibrium (hermiteReal k) (1 / 2 : ℝ) ∧
    IsPerformativeEquilibrium (hermiteReal k) 1 ∧
    HasDerivAt (hermiteReal k)
      ((k * Nat.choose (2 * k - 1) k : ℝ) / 4 ^ (k - 1)) (1 / 2 : ℝ) ∧
    (3 / 2 : ℝ) ≤ (k * Nat.choose (2 * k - 1) k : ℝ) / 4 ^ (k - 1) ∧
    (¬ ∃ (r ρ : ℝ), IsContractiveBasin (hermiteReal k) (1 / 2 : ℝ) r ρ) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      0 ≤ hermiteReal k ε ∧ hermiteReal k ε ≤ (Nat.choose (2 * k - 1) k : ℝ) * ε ^ k ∧
      0 ≤ 1 - hermiteReal k (1 - ε) ∧
        1 - hermiteReal k (1 - ε) ≤ (Nat.choose (2 * k - 1) k : ℝ) * ε ^ k) := by
  have hk1 : 1 ≤ k := by omega
  have hfixHalf : IsPerformativeEquilibrium (hermiteReal k) (1 / 2 : ℝ) := by
    unfold IsPerformativeEquilibrium
    have hs := hermiteReal_symm hk1 (1 / 2 : ℝ)
    norm_num at hs; linarith
  have hderiv : HasDerivAt (hermiteReal k)
      ((k * Nat.choose (2 * k - 1) k : ℝ) / 4 ^ (k - 1)) (1 / 2 : ℝ) := by
    refine (hasDerivAt_hermiteReal hk1 (1 / 2 : ℝ)).congr_deriv ?_
    have hprod : ((1 / 2 : ℝ) ^ (k - 1)) * ((1 - (1 / 2 : ℝ)) ^ (k - 1)) = (1 / 4 : ℝ) ^ (k - 1) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← mul_pow]; norm_num
    rw [mul_assoc, hprod, one_div_pow]; ring
  have hslope_ge : (3 / 2 : ℝ) ≤ (k * Nat.choose (2 * k - 1) k : ℝ) / 4 ^ (k - 1) := by
    have hnat : (3 * 4 ^ (k - 1) : ℝ) ≤ 2 * (k * Nat.choose (2 * k - 1) k : ℝ) := by
      exact_mod_cast hermite_mid_slope_nat_bound hk
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 4 ^ (k - 1))]
    linarith
  have hno_basin : ¬ ∃ (r ρ : ℝ), IsContractiveBasin (hermiteReal k) (1 / 2 : ℝ) r ρ :=
    (expansive_performative_repels_center (hermiteReal k) (1 / 2)
      ((k * Nat.choose (2 * k - 1) k : ℝ) / 4 ^ (k - 1)) hfixHalf hderiv (by linarith)).2
  refine ⟨hermiteReal_zero hk1, hfixHalf, hermiteReal_one hk1, hderiv, hslope_ge, hno_basin,
    fun ε hε0 hε1 => ?_⟩
  have hb := hermiteReal_bleed_bound hk1 hε0 hε1
  have hsym := hermiteReal_symm hk1 ε
  exact ⟨hb.1, hb.2, by linarith, by linarith⟩

end AffineConjugacyAndPitchforkTower

/-! ## Section 2: Commuting Lock-In vs. Noncommutative Peirce Off-Diagonal Escape -/

section CommutingLockInVsPeirceEscape

/-- Peirce diagonal projection `M W M + (1 - M) W (1 - M)` relative to an idempotent `M`. -/
def peirceDiag {R : Type*} [Ring R] (M W : R) : R :=
  M * W * M + (1 - M) * W * (1 - M)

/-- Peirce off-diagonal (tangent) projection `M W (1 - M) + (1 - M) W M` relative to `M`. -/
def peirceOffDiag {R : Type*} [Ring R] (M W : R) : R :=
  M * W * (1 - M) + (1 - M) * W * M

/-- Associative ring commutator `[A, B] = A B - B A`. -/
def ringComm {R : Type*} [Ring R] (A B : R) : R :=
  A * B - B * A

/-- Exact Peirce decomposition and projection orthogonality for any idempotent `M² = M`. -/
theorem peirce_decomposition_identities {R : Type*} [Ring R] (M W : R) (hM : M * M = M) :
    W = peirceDiag M W + peirceOffDiag M W ∧
    peirceDiag M (peirceOffDiag M W) = 0 ∧
    peirceOffDiag M (peirceDiag M W) = 0 ∧
    peirceDiag M (peirceDiag M W) = peirceDiag M W ∧
    peirceOffDiag M (peirceOffDiag M W) = peirceOffDiag M W := by
  have hM1 : M * (1 - M) = 0 := by rw [mul_sub, mul_one, hM, sub_self]
  have h1M : (1 - M) * M = 0 := by rw [sub_mul, one_mul, hM, sub_self]
  have h11 : (1 - M) * (1 - M) = 1 - M := by
    calc (1 - M) * (1 - M) = 1 - M - M + M * M := by noncomm_ring
      _ = 1 - M := by rw [hM]; noncomm_ring
  refine ⟨by unfold peirceDiag peirceOffDiag; noncomm_ring, ?_, ?_, ?_, ?_⟩
  · unfold peirceDiag peirceOffDiag
    calc _ = (M * M * W) * ((1 - M) * M) + (M * (1 - M)) * (W * M * M) +
          ((1 - M) * M) * (W * (1 - M) * (1 - M)) + ((1 - M) * (1 - M) * W) * (M * (1 - M)) := by
            noncomm_ring
      _ = 0 := by rw [hM1, h1M]; simp
  · unfold peirceDiag peirceOffDiag
    calc _ = (M * M * W) * (M * (1 - M)) + (M * (1 - M)) * (W * (1 - M) * (1 - M)) +
          ((1 - M) * M) * (W * M * M) + ((1 - M) * (1 - M) * W) * ((1 - M) * M) := by
            noncomm_ring
      _ = 0 := by rw [hM1, h1M]; simp
  · unfold peirceDiag
    calc _ = (M * M) * W * (M * M) + (M * (1 - M)) * W * ((1 - M) * M) +
          ((1 - M) * M) * W * (M * (1 - M)) + ((1 - M) * (1 - M)) * W * ((1 - M) * (1 - M)) := by
            noncomm_ring
      _ = M * W * M + (1 - M) * W * (1 - M) := by rw [hM, hM1, h1M, h11]; simp
  · unfold peirceOffDiag
    calc _ = (M * M) * W * ((1 - M) * (1 - M)) + (M * (1 - M)) * W * (M * (1 - M)) +
          ((1 - M) * M) * W * ((1 - M) * M) + ((1 - M) * (1 - M)) * W * (M * M) := by
            noncomm_ring
      _ = M * W * (1 - M) + (1 - M) * W * M := by rw [hM, hM1, h1M, h11]; simp

/-- **Peirce Characterization of Commutation:** `Commute M W ↔ peirceOffDiag M W = 0`. -/
theorem commute_iff_peirceOffDiag_zero {R : Type*} [Ring R] (M W : R) (hM : M * M = M) :
    Commute M W ↔ peirceOffDiag M W = 0 := by
  have hM1 : M * (1 - M) = 0 := by rw [mul_sub, mul_one, hM, sub_self]
  have h1M : (1 - M) * M = 0 := by rw [sub_mul, one_mul, hM, sub_self]
  constructor
  · intro hcomm
    unfold peirceOffDiag
    have h1 : M * W * (1 - M) = W * (M * (1 - M)) := by rw [hcomm.eq, mul_assoc]
    have h2 : (1 - M) * W * M = (1 - M) * M * W := by rw [mul_assoc, ← hcomm.eq, ← mul_assoc]
    rw [h1, h2, hM1, h1M]; simp
  · intro hoff
    have hleft : M * peirceOffDiag M W = 0 := by rw [hoff, mul_zero]
    have hright : peirceOffDiag M W * M = 0 := by rw [hoff, zero_mul]
    have hMW1 : M * W * (1 - M) = 0 := by
      unfold peirceOffDiag at hleft
      have hrew : M * (M * W * (1 - M) + (1 - M) * W * M) =
          (M * M) * W * (1 - M) + (M * (1 - M)) * (W * M) := by noncomm_ring
      rw [hrew, hM, hM1, zero_mul, add_zero] at hleft; exact hleft
    have h1WM : (1 - M) * W * M = 0 := by
      unfold peirceOffDiag at hright
      have hrew : (M * W * (1 - M) + (1 - M) * W * M) * M =
          (M * W) * ((1 - M) * M) + (1 - M) * W * (M * M) := by noncomm_ring
      rw [hrew, hM, h1M, mul_zero, zero_add] at hright; exact hright
    show M * W = W * M
    have hA : M * W = M * W * M := sub_eq_zero.mp (by
      rw [show M * W - M * W * M = M * W * (1 - M) by noncomm_ring]; exact hMW1)
    have hB : W * M = M * W * M := sub_eq_zero.mp (by
      rw [show W * M - M * W * M = (1 - M) * W * M by noncomm_ring]; exact h1WM)
    rw [hA, hB]

/-- **Commuting Performative Lock-In Theorem:**
Any perturbation `W` commuting with an idempotent `M² = M` has zero Peirce off-diagonal escape,
stays trapped in the diagonal Peirce blocks under `P_k(M + W) - M`, and vanishes to order `k`. -/
theorem commuting_perturbation_locked_to_peirceDiag_and_order_k {R : Type*} [Ring R]
    {k : ℕ} (hk : 1 ≤ k) (M W : R) (hM : M * M = M) (hcomm : Commute M W) :
    peirceOffDiag M W = 0 ∧
    W = peirceDiag M W ∧
    peirceOffDiag M (Polynomial.aeval (M + W) (hermitePoly k) - M) = 0 ∧
    (∃ Q : R, Polynomial.aeval (M + W) (hermitePoly k) - M = W ^ k * Q) ∧
    (3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M = (1 - 2 * M) * (3 * W ^ 2) - 2 * W ^ 3 := by
  have hoffW : peirceOffDiag M W = 0 := (commute_iff_peirceOffDiag_zero M W hM).mp hcomm
  have hdiagW : W = peirceDiag M W := by
    have h := (peirce_decomposition_identities M W hM).1; rw [hoffW, add_zero] at h; exact h
  have hcomm_sum : Commute M (M + W) := (Commute.refl M).add_right hcomm
  have hcomm_poly : Commute M (Polynomial.aeval (M + W) (hermitePoly k)) := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Commute.sum_right _ _ _ fun i _ => ?_
    rw [Algebra.smul_def, eq_intCast]
    exact Commute.intCast_right.mul_right (hcomm_sum.pow_right i)
  have hoffP : peirceOffDiag M (Polynomial.aeval (M + W) (hermitePoly k) - M) = 0 :=
    (commute_iff_peirceOffDiag_zero M _ hM).mp (hcomm_poly.sub_right (Commute.refl M))
  have hP2 : (3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M = (1 - 2 * M) * (3 * W ^ 2) - 2 * W ^ 3 := by
    have hdecomp := (noncomm_P2_peirce_decomposition M W hM).1
    have hMW2 : W * M * W = M * W ^ 2 := by rw [← hcomm.eq, mul_assoc, sq]
    have hW2M : W ^ 2 * M = M * W ^ 2 := (hcomm.pow_right 2).symm.eq
    rw [show M * W * (1 - M) + (1 - M) * W * M = peirceOffDiag M W from rfl, hoffW, zero_add,
      hMW2, hW2M] at hdecomp
    rw [hdecomp]; noncomm_ring
  exact ⟨hoffW, hdiagW, hoffP, ⟨_, commute_hermite_perturbation_order_k hk M W hM hcomm⟩, hP2⟩

/-- **Exact Peirce Off-Diagonal Identity for Ring Commutators:** `[Ω, M]` is 100% Peirce off-diagonal. -/
theorem ringComm_purely_peirceOffDiag {R : Type*} [Ring R] (M Ω : R) (hM : M * M = M) :
    M * ringComm Ω M * M = 0 ∧
    (1 - M) * ringComm Ω M * (1 - M) = 0 ∧
    peirceDiag M (ringComm Ω M) = 0 ∧
    peirceOffDiag M (ringComm Ω M) = ringComm Ω M := by
  have hM1 : M * (1 - M) = 0 := by rw [mul_sub, mul_one, hM, sub_self]
  have h1M : (1 - M) * M = 0 := by rw [sub_mul, one_mul, hM, sub_self]
  have hMM : M * ringComm Ω M * M = 0 := by
    unfold ringComm
    calc M * (Ω * M - M * Ω) * M = M * Ω * (M * M) - (M * M) * Ω * M := by noncomm_ring
      _ = M * Ω * M - M * Ω * M := by rw [hM]
      _ = 0 := sub_self _
  have h11 : (1 - M) * ringComm Ω M * (1 - M) = 0 := by
    unfold ringComm
    calc (1 - M) * (Ω * M - M * Ω) * (1 - M)
        = (1 - M) * Ω * (M * (1 - M)) - ((1 - M) * M) * Ω * (1 - M) := by noncomm_ring
      _ = 0 := by rw [hM1, h1M]; simp
  have hdiag : peirceDiag M (ringComm Ω M) = 0 := by unfold peirceDiag; rw [hMM, h11, add_zero]
  have hoff : peirceOffDiag M (ringComm Ω M) = ringComm Ω M := by
    have h := (peirce_decomposition_identities M (ringComm Ω M) hM).1
    rw [hdiag, zero_add] at h; exact h.symm
  exact ⟨hMM, h11, hdiag, hoff⟩

/-- Symmetry preservation: for symmetric `Mᵀ = M` and skew-symmetric `Ωᵀ = -Ω`, `[Ω, M]` is
symmetric AND 100% Peirce off-diagonal when `M² = M`. -/
theorem skewComm_symmetric_and_peirceOffDiag {B : ℕ}
    (M Ω : Matrix (Fin B) (Fin B) ℝ) (hM_idemp : M * M = M)
    (hM_sym : Mᵀ = M) (hΩ_skew : Ωᵀ = -Ω) :
    (ringComm Ω M)ᵀ = ringComm Ω M ∧
    M * ringComm Ω M * M = 0 ∧
    (1 - M) * ringComm Ω M * (1 - M) = 0 ∧
    peirceOffDiag M (ringComm Ω M) = ringComm Ω M := by
  have hsym : (ringComm Ω M)ᵀ = ringComm Ω M := by
    unfold ringComm
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hM_sym, hΩ_skew]
    simp [sub_eq_add_neg, add_comm]
  have hp := ringComm_purely_peirceOffDiag M Ω hM_idemp
  exact ⟨hsym, hp.1, hp.2.1, hp.2.2.2⟩

/-- **Zero Linear Braking Escape Theorem (`P_2` on Commutator Tangent `ε • [Ω, M]`):**
`P_2(M + ε • [Ω, M]) - M = ε • [Ω, M] + ε² • R₂`, preserving unit first-order tangent velocity
while keeping diagonal bleed strictly `O(ε²)`. -/
theorem peirce_commutator_zero_linear_braking_P2 {R : Type*} [Ring R] [Algebra ℝ R]
    (M Ω : R) (hM : M * M = M) (ε : ℝ) :
    let T := ringComm Ω M
    let W := ε • T
    let R₂ := 3 * T ^ 2 - 2 * (M * T ^ 2 + T * M * T + T ^ 2 * M) - 2 * (ε • T ^ 3)
    (3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M = ε • T + (ε ^ 2) • R₂ ∧
    M * ((3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M) * M = (ε ^ 2) • (M * R₂ * M) := by
  intro T W R₂
  have hdecomp := noncomm_P2_peirce_decomposition M W hM
  have hoff_W : M * W * (1 - M) + (1 - M) * W * M = ε • T := by
    have hsm : M * (ε • T) * (1 - M) + (1 - M) * (ε • T) * M = ε • peirceOffDiag M T := by
      unfold peirceOffDiag
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]
    rw [hsm, (ringComm_purely_peirceOffDiag M Ω hM).2.2.2]
  have hrem : 3 * W ^ 2 - 2 * (M * W ^ 2 + W * M * W + W ^ 2 * M) - 2 * W ^ 3 = (ε ^ 2) • R₂ := by
    have hW2 : W ^ 2 = (ε ^ 2) • T ^ 2 := by dsimp only [W]; rw [smul_pow]
    have hW3 : W ^ 3 = (ε ^ 2) • (ε • T ^ 3) := by
      dsimp only [W]; rw [smul_pow, smul_smul, show ε ^ 2 * ε = ε ^ 3 by ring]
    have hWMW : W * M * W = (ε ^ 2) • (T * M * T) := by
      dsimp only [W]; simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, sq]
    dsimp only [R₂]
    rw [hW2, hWMW, hW3]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, ← smul_sub]
  refine ⟨?_, ?_⟩
  · rw [hdecomp.1, hoff_W, hrem]
  · rw [hdecomp.2, hrem, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- **Explicit Non-Vacuous `2 × 2` Matrix Witness Separating Commuting Lock-In from Peirce Escape:** -/
theorem peirce_escape_vs_commuting_lockin_witness (ε : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let W_diag : Matrix (Fin 2) (Fin 2) ℝ := !![ε, 0; 0, -ε]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let T := ringComm Ω M
    let respDiag : Matrix (Fin 2) (Fin 2) ℝ := 3 * (M + W_diag) ^ 2 - 2 * (M + W_diag) ^ 3 - M
    let respEsc : Matrix (Fin 2) (Fin 2) ℝ := 3 * (M + ε • T) ^ 2 - 2 * (M + ε • T) ^ 3 - M
    M * M = M ∧ Mᵀ = M ∧ Ωᵀ = -Ω ∧ Commute M W_diag ∧
    peirceOffDiag M W_diag = 0 ∧
    peirceDiag M T = 0 ∧
    respDiag 0 1 = 0 ∧
    respEsc 0 1 = ε - 2 * ε ^ 3 ∧
    (0 < ε → ε < 1 / 2 → 0 < respEsc 0 1) := by
  intro M W_diag Ω T respDiag respEsc
  have hM : M * M = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hMsym : Mᵀ = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hΩskew : Ωᵀ = -Ω := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω]
  have hcomm : Commute M W_diag := by
    show M * W_diag = W_diag * M
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, W_diag, Matrix.mul_apply]
  have hT_eq : T = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, ringComm, Ω, M]
  have h32 : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      ((3 * A - 2 * B - M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) = 3 * A 0 1 - 2 * B 0 1 := by
    intro A B
    have h3 : (3 : Matrix (Fin 2) (Fin 2) ℝ) * A = (3 : ℝ) • A := by
      rw [show (3 : Matrix (Fin 2) (Fin 2) ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
      module
    have h2 : (2 : Matrix (Fin 2) (Fin 2) ℝ) * B = (2 : ℝ) • B := by
      rw [show (2 : Matrix (Fin 2) (Fin 2) ℝ) = 1 + 1 by norm_num, add_mul, one_mul]
      module
    rw [h3, h2]
    simp [M]
  have hdiag01 : respDiag 0 1 = 0 := by
    have hsq : (M + W_diag) ^ 2 = !![(1 + ε) ^ 2, 0; 0, ε ^ 2] := by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, W_diag, Matrix.mul_apply] <;> ring
    have hcu : (M + W_diag) ^ 3 = !![(1 + ε) ^ 3, 0; 0, -ε ^ 3] := by
      rw [pow_succ, hsq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, W_diag, Matrix.mul_apply] <;> ring
    dsimp only [respDiag]; rw [h32, hsq, hcu]; norm_num
  have hoff01 : respEsc 0 1 = ε - 2 * ε ^ 3 := by
    have hsq : (M + ε • T) ^ 2 = !![1 + ε ^ 2, ε; ε, ε ^ 2] := by
      rw [sq, hT_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply] <;> ring
    have hcu : (M + ε • T) ^ 3 = !![1 + 2 * ε ^ 2, ε + ε ^ 3; ε + ε ^ 3, ε ^ 2] := by
      rw [pow_succ, hsq, hT_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply] <;> ring
    dsimp only [respEsc]; rw [h32, hsq, hcu]; simp; ring
  refine ⟨hM, hMsym, hΩskew, hcomm,
    (commute_iff_peirceOffDiag_zero M W_diag hM).mp hcomm,
    (ringComm_purely_peirceOffDiag M Ω hM).2.2.1,
    hdiag01, hoff01, fun h0 hhalf => ?_⟩
  rw [hoff01, show ε - 2 * ε ^ 3 = ε * (1 - 2 * ε ^ 2) by ring]
  exact mul_pos h0 (by nlinarith)

end CommutingLockInVsPeirceEscape

/-! ## Section 3: Exact `O(B r²)` Factored Peirce ODE Equivalence & `D4` `S_B` Equivariance -/

section FactoredPeirceODEAndEquivariance

/-- Matrix order-2 Hermite purifier `P_2(M) = 3 M² - 2 M³`. -/
def hermiteP2Mat {B : ℕ} (M : Matrix (Fin B) (Fin B) ℝ) : Matrix (Fin B) (Fin B) ℝ :=
  (3 : ℝ) • (M ^ 2) - (2 : ℝ) • (M ^ 3)

/-- Full `B × B` continuous Peirce switching vector field `γ (P_2(M) - M) + [Ω, M]`. -/
def peirceSwitchingRHS {B : ℕ} (γ : ℝ) (Ω M : Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Fin B) (Fin B) ℝ :=
  γ • (hermiteP2Mat M - M) + (Ω * M - M * Ω)

/-- Factored `O(B r²)` tall-skinny Peirce switching vector field on `U : Matrix (Fin B) (Fin r) ℝ`:
`dU/dt = (γ / 2) U (3 G - 2 G² - I_r) + Ω U`, where `G = Uᵀ U`. -/
def factoredPeirceRHS {B r : ℕ} (γ : ℝ) (Ω : Matrix (Fin B) (Fin B) ℝ)
    (U : Matrix (Fin B) (Fin r) ℝ) : Matrix (Fin B) (Fin r) ℝ :=
  (γ / 2) • (U * ((3 : ℝ) • (Uᵀ * U) - (2 : ℝ) • ((Uᵀ * U) ^ 2) - 1)) + Ω * U

/-- Discrete Euler step for the factored `O(B r²)` Peirce switching ODE (`D1`/`D4`-clean). -/
def factoredPeirceEulerStep {B r : ℕ} (dt γ : ℝ) (Ω : Matrix (Fin B) (Fin B) ℝ)
    (U : Matrix (Fin B) (Fin r) ℝ) : Matrix (Fin B) (Fin r) ℝ :=
  U + dt • factoredPeirceRHS γ Ω U

/-- **Exact Algebraic `O(B r²)` Factored Lift (`V Uᵀ + U Vᵀ = γ(P_2(M) - M) + [Ω, M]`):** -/
theorem factoredPeirce_lift_algebraic_exact {B r : ℕ} (γ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω) (U : Matrix (Fin B) (Fin r) ℝ) :
    let M := U * Uᵀ
    let V := factoredPeirceRHS γ Ω U
    V * Uᵀ + U * Vᵀ = peirceSwitchingRHS γ Ω M := by
  intro M V
  set G : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U
  set K : Matrix (Fin r) (Fin r) ℝ := (3 : ℝ) • G - (2 : ℝ) • (G ^ 2) - 1
  have hG_sym : Gᵀ = G := by
    dsimp only [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG2_sym : (G ^ 2)ᵀ = G ^ 2 := by
    rw [sq, Matrix.transpose_mul, hG_sym]
  have hK_sym : Kᵀ = K := by
    dsimp only [K]
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, hG_sym, hG2_sym]
  have hM2 : U * G * Uᵀ = M ^ 2 := by
    dsimp only [G, M]; rw [sq, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ]
  have hM3 : U * (G ^ 2) * Uᵀ = M ^ 3 := by
    dsimp only [G, M]; rw [sq, pow_succ, sq]; simp only [Matrix.mul_assoc]
  have hUKUT : U * K * Uᵀ = hermiteP2Mat M - M := by
    dsimp only [K, hermiteP2Mat]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_one, hM2, hM3]
  have hV_eq : V = (γ / 2) • (U * K) + Ω * U := rfl
  have hVT : Vᵀ = (γ / 2) • (K * Uᵀ) + Uᵀ * (-Ω) := by
    rw [hV_eq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, hK_sym, hΩ]
  rw [hVT, hV_eq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U K Uᵀ,
    ← Matrix.mul_assoc U Uᵀ (-Ω), Matrix.mul_neg]
  change (γ / 2) • (U * K * Uᵀ) + Ω * M + ((γ / 2) • (U * K * Uᵀ) + -(M * Ω)) =
    γ • (hermiteP2Mat M - M) + (Ω * M - M * Ω)
  rw [hUKUT]
  have hhalf : (γ / 2) • (hermiteP2Mat M - M) + (γ / 2) • (hermiteP2Mat M - M) =
      γ • (hermiteP2Mat M - M) := by rw [← add_smul, add_halves]
  rw [← hhalf, show Ω * M - M * Ω = Ω * M + -(M * Ω) from sub_eq_add_neg _ _]
  abel

/-- **Continuous-Time Calculus ODE Lift (`HasDerivAt`):**
Whenever `U : ℝ → Matrix (Fin B) (Fin r) ℝ` solves the factored `O(B r²)` ODE entrywise at `t`,
`M(t) = U(t) U(t)ᵀ` solves the full `B × B` Peirce switching ODE entrywise at `t`. -/
theorem factoredPeirce_hasDerivAt_lift {B r : ℕ} (γ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω)
    (U : ℝ → Matrix (Fin B) (Fin r) ℝ) (t : ℝ)
    (hU : ∀ i k, HasDerivAt (fun s => U s i k) (factoredPeirceRHS γ Ω (U t) i k) t) :
    ∀ i j : Fin B,
      HasDerivAt (fun s => (U s * (U s)ᵀ) i j)
        (peirceSwitchingRHS γ Ω (U t * (U t)ᵀ) i j) t := by
  intro i j
  have hfun : (fun s => (U s * (U s)ᵀ) i j) = fun s => ∑ k : Fin r, U s i k * U s j k := by
    funext s; simp [Matrix.mul_apply]
  rw [hfun]
  have hsum : HasDerivAt (fun s => ∑ k : Fin r, U s i k * U s j k)
      (∑ k : Fin r, (factoredPeirceRHS γ Ω (U t) i k * U t j k +
        U t i k * factoredPeirceRHS γ Ω (U t) j k)) t :=
    HasDerivAt.fun_sum fun k _ => (hU i k).mul (hU j k)
  refine hsum.congr_deriv ?_
  have hlift := congrFun (congrFun (factoredPeirce_lift_algebraic_exact γ Ω hΩ (U t)) i) j
  rw [← hlift]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]

/-- **Rank-1 Decoupling Law (Closes the Loop Between §1 Pitchfork & §3 Factored ODE):**
For `r = 1` (`s = ‖u‖² = (Uᵀ U)_{0,0}`) and skew `Ωᵀ = -Ω`, the skew rotation drops out
identically (`uᵀ Ω u = 0`) and `ds/dt = γ (hermiteReal 2 s - s) = -γ s (s - 1) (2s - 1)`. -/
theorem factoredPeirce_rankOne_normSq_ode {B : ℕ} (γ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω)
    (U : Matrix (Fin B) (Fin 1) ℝ) :
    let V := factoredPeirceRHS γ Ω U
    let s := (Uᵀ * U) 0 0
    (Uᵀ * Ω * U) 0 0 = 0 ∧
    (Vᵀ * U + Uᵀ * V) 0 0 = γ * (hermiteReal 2 s - s) ∧
    γ * (hermiteReal 2 s - s) = -(γ * s * (s - 1) * (2 * s - 1)) ∧
    (0 < γ → 1 / 2 < s → s < 1 → 0 < (Vᵀ * U + Uᵀ * V) 0 0) ∧
    (0 < γ → 0 < s → s < 1 / 2 → (Vᵀ * U + Uᵀ * V) 0 0 < 0) := by
  intro V s
  set G : Matrix (Fin 1) (Fin 1) ℝ := Uᵀ * U
  have hskew0 : (Uᵀ * Ω * U) 0 0 = 0 := by
    have ht : ((Uᵀ * Ω * U)ᵀ) 0 0 = (Uᵀ * Ω * U) 0 0 := rfl
    have hneg : (Uᵀ * Ω * U)ᵀ = -(Uᵀ * Ω * U) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΩ]
      simp [Matrix.mul_assoc]
    rw [hneg, Matrix.neg_apply] at ht; linarith
  have hG2 : (G ^ 2) 0 0 = s ^ 2 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_one]; dsimp only [G, s]; ring
  have hG3 : (G * (G ^ 2)) 0 0 = s ^ 3 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, hG2]; dsimp only [G, s]; ring
  have hUTV : (Uᵀ * V) 0 0 = (γ / 2) * (3 * s ^ 2 - 2 * s ^ 3 - s) := by
    have h1 : Uᵀ * V = (γ / 2) • (G * ((3 : ℝ) • G - (2 : ℝ) • (G ^ 2) - 1)) + Uᵀ * Ω * U := by
      dsimp only [V, G, factoredPeirceRHS]
      rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [h1, Matrix.add_apply, hskew0, add_zero, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, ← sq, hG2, hG3]
  have hVTU : (Vᵀ * U) 0 0 = (Uᵀ * V) 0 0 := by
    have : (Uᵀ * V)ᵀ = Vᵀ * U := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← this]; rfl
  have hsum : (Vᵀ * U + Uᵀ * V) 0 0 = γ * (hermiteReal 2 s - s) := by
    rw [Matrix.add_apply, hVTU, hUTV, hermiteReal_two]; ring
  have hfac : γ * (hermiteReal 2 s - s) = -(γ * s * (s - 1) * (2 * s - 1)) := by
    rw [hermiteReal_two]; ring
  refine ⟨hskew0, hsum, hfac, fun hγ hs1 hs2 => ?_, fun hγ hs0 hs1 => ?_⟩
  · rw [hsum, hfac, show -(γ * s * (s - 1) * (2 * s - 1)) = γ * s * (1 - s) * (2 * s - 1) by ring]
    exact mul_pos (mul_pos (mul_pos hγ (by linarith)) (by linarith)) (by linarith)
  · rw [hsum, hfac, show -(γ * s * (s - 1) * (2 * s - 1)) = -(γ * s * (1 - s) * (1 - 2 * s)) by ring]
    exact neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos hγ hs0) (by linarith)) (by linarith))

/-! ### Exact `D4` `S_B` Chart-Permutation Equivariance (Wired to `OrganismDynamics.permMat`) -/

/-- Left chart-row permutation action `(σ • U)_{i,k} = U_{σ⁻¹(i), k}` (`= permMat σ 1 U`). -/
def permRows {B r : ℕ} (σ : Equiv.Perm (Fin B)) (U : Matrix (Fin B) (Fin r) ℝ) :
    Matrix (Fin B) (Fin r) ℝ :=
  fun i k => U (σ.symm i) k

/-- Conjugation chart permutation action `(σ • A)_{i,j} = A_{σ⁻¹(i), σ⁻¹(j)}` (`= permMat σ σ A`). -/
def permConj {B : ℕ} (σ : Equiv.Perm (Fin B)) (A : Matrix (Fin B) (Fin B) ℝ) :
    Matrix (Fin B) (Fin B) ℝ :=
  permMat σ σ A

lemma permRows_eq_permMat {B r : ℕ} (σ : Equiv.Perm (Fin B)) (U : Matrix (Fin B) (Fin r) ℝ) :
    permRows σ U = permMat σ (1 : Equiv.Perm (Fin r)) U := rfl
lemma permRows_gram_invariant {B r : ℕ} (σ : Equiv.Perm (Fin B)) (U : Matrix (Fin B) (Fin r) ℝ) :
    (permRows σ U)ᵀ * permRows σ U = Uᵀ * U := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, permRows]
  exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl
lemma permRows_outer_eq_permConj {B r : ℕ} (σ : Equiv.Perm (Fin B)) (U : Matrix (Fin B) (Fin r) ℝ) :
    permRows σ U * (permRows σ U)ᵀ = permConj σ (U * Uᵀ) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, permRows, permConj, permMat]
lemma permConj_mul_permRows {B r : ℕ} (σ : Equiv.Perm (Fin B))
    (A : Matrix (Fin B) (Fin B) ℝ) (U : Matrix (Fin B) (Fin r) ℝ) :
    permConj σ A * permRows σ U = permRows σ (A * U) := by
  ext i k; simp only [Matrix.mul_apply, permConj, permRows, permMat]
  exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl
lemma permRows_mul_right {B r : ℕ} (σ : Equiv.Perm (Fin B))
    (U : Matrix (Fin B) (Fin r) ℝ) (K : Matrix (Fin r) (Fin r) ℝ) :
    permRows σ U * K = permRows σ (U * K) := by
  ext i k; simp only [Matrix.mul_apply, permRows]
lemma permConj_mul {B : ℕ} (σ : Equiv.Perm (Fin B)) (A C : Matrix (Fin B) (Fin B) ℝ) :
    permConj σ A * permConj σ C = permConj σ (A * C) := by
  ext i j; simp only [Matrix.mul_apply, permConj, permMat]
  exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl
lemma permConj_one {B : ℕ} (σ : Equiv.Perm (Fin B)) :
    permConj σ (1 : Matrix (Fin B) (Fin B) ℝ) = 1 := by
  ext i j; simp only [permConj, permMat, Matrix.one_apply, σ.symm.injective.eq_iff]
lemma permConj_pow {B : ℕ} (σ : Equiv.Perm (Fin B)) (A : Matrix (Fin B) (Fin B) ℝ) (n : ℕ) :
    (permConj σ A) ^ n = permConj σ (A ^ n) := by
  induction n with | zero => simp [permConj_one] | succ m ih => rw [pow_succ, pow_succ, ih, permConj_mul]

/-- **Exact `D4` `S_B` Equivariance of the Factored `O(B r²)` Peirce Switching Vector Field:** -/
theorem permRows_factoredPeirceRHS_equivariant {B r : ℕ} (σ : Equiv.Perm (Fin B))
    (γ : ℝ) (Ω : Matrix (Fin B) (Fin B) ℝ) (U : Matrix (Fin B) (Fin r) ℝ) :
    factoredPeirceRHS γ (permConj σ Ω) (permRows σ U) =
      permRows σ (factoredPeirceRHS γ Ω U) := by
  unfold factoredPeirceRHS
  rw [permRows_gram_invariant, permRows_mul_right, permConj_mul_permRows]
  ext i k; rfl

/-- **Exact `D4` `S_B` Equivariance of the Discrete Factored Euler Step (`Stage A4/A5` Ready):** -/
theorem permRows_factoredPeirceEulerStep_equivariant {B r : ℕ} (σ : Equiv.Perm (Fin B))
    (dt γ : ℝ) (Ω : Matrix (Fin B) (Fin B) ℝ) (U : Matrix (Fin B) (Fin r) ℝ) :
    factoredPeirceEulerStep dt γ (permConj σ Ω) (permRows σ U) =
      permRows σ (factoredPeirceEulerStep dt γ Ω U) := by
  unfold factoredPeirceEulerStep
  rw [permRows_factoredPeirceRHS_equivariant]
  ext i k; rfl

/-- **Exact `D4` `S_B` Equivariance of the Full `B × B` Matrix Peirce Switching Vector Field:** -/
theorem permConj_peirceSwitchingRHS_equivariant {B : ℕ} (σ : Equiv.Perm (Fin B))
    (γ : ℝ) (Ω M : Matrix (Fin B) (Fin B) ℝ) :
    peirceSwitchingRHS γ (permConj σ Ω) (permConj σ M) =
      permConj σ (peirceSwitchingRHS γ Ω M) := by
  unfold peirceSwitchingRHS hermiteP2Mat
  rw [permConj_pow, permConj_pow, permConj_mul, permConj_mul]
  ext i j; rfl

end FactoredPeirceODEAndEquivariance

end

end Relic.PerformativePitchforkAndPeirceEscape
