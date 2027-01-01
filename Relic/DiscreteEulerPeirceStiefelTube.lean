import Mathlib
import Relic.PerformativePitchforkAndPeirceEscape
import Relic.Foundations.HermiteIdempotentPurification

/-!
# Discrete-Time Euler Stiefel-Tube Invariance & `D3` Cauchy Contraction for Factored Peirce Switching

Machine-checked (`0 sorry`, 3 standard axioms `[Classical.choice, Quot.sound, propext]`, `NO DATA`
general `law` extent) discrete-time stability and `D3`/`D4` certification of
`PerformativePitchforkAndPeirceEscape.factoredPeirceEulerStep`:

1. **§1 Frobenius Algebra & `γ = 0` Pure-Rotation Euler Blowup Adversary:**
   `frobNorm_add_le`, `frobNorm_mul_le`, `frobNormSq_le_of_gram_defect`
   (`‖U‖_F² ≤ r + √r ‖Uᵀ U - I_r‖_F`), `pureRotEulerStep_gram_exact`,
   `pureRotEulerStep_frobNormSq_exact`, `pureRotEulerStep_isometry_exponential_blowup`, and
   `skewRot2_blowup_witness`.
2. **§2 Exact Multi-Rank Discrete Gram Recursion, `D4` Iterate Equivariance & Rank-1 Stiefel Tube:**
   `permRows_factoredPeirceEulerStep_iterate_equivariant`, `factoredPeirceEulerStep_gram_exact`,
   `rankOne_eulerStep_normSq_exact`, `rankOne_stiefel_tube_contraction_and_invariant`, and
   `rankOne_stiefel_tube_all_N` (`ρ = (9/4) dt ω² / γ` invariant for ALL `N : ℕ`).
3. **§3 Multi-Rank (`r ≥ 1`) Frobenius Stiefel-Tube Invariance (`N → ∞`, Zero Cumulative Drift):**
   `multirank_stiefel_tube_one_step` and `multirank_stiefel_tube_all_N` (`‖G_N - I_r‖_F ≤ ρ`
   inductively for ALL `N : ℕ`).
4. **§4 Discrete Grönwall Stability & `D3` `G → 2G → 4G` Euler Cauchy Contraction (`≤ 0.60`):**
   `discrete_gronwall_bound`, `factoredPeirceEulerStep_lipschitz_on_ball`,
   `euler_cauchy_contraction_060` (`85 C₂ h ≤ 4 ‖c₁‖ ⇒ ratio ≤ 3/5`), and
   `euler_cauchy_contraction_eps` (`(15 + 20 ε) C₂ h ≤ 8 ε ‖c₁‖ ⇒ ratio ≤ 1/2 + ε`).
-/

namespace Relic.DiscreteEulerPeirceStiefelTube

set_option autoImplicit false

open scoped BigOperators Matrix
open Relic.PerformativePitchforkAndPeirceEscape
open Relic.Foundations.HermiteIdempotentPurification

noncomputable section

/-! ## Section 1: Elementary Frobenius Algebra & `γ = 0` Pure-Rotation Euler Blowup Adversary -/

section FrobeniusAndPureRotAdversary

/-- Squared Frobenius norm `∑_{i,j} A_{i,j}²` on finite real matrices. -/
def frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2
/-- Frobenius norm `√(∑_{i,j} A_{i,j}²)` on finite real matrices. -/
def frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := Real.sqrt (frobNormSq A)

lemma frobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma frobNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _
lemma frobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)
lemma frobNormSq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobNormSq Aᵀ = frobNormSq A := by
  unfold frobNormSq; rw [Finset.sum_comm]; rfl
lemma frobNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm; rw [frobNormSq_transpose]
lemma frobNormSq_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobNormSq (-A) = frobNormSq A := by
  unfold frobNormSq; simp
lemma frobNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobNorm (-A) = frobNorm A := by
  unfold frobNorm; rw [frobNormSq_neg]
lemma frobNormSq_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq; simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
lemma frobNorm_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm; rw [frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Frobenius triangle inequality via finite Cauchy–Schwarz on `Fin m × Fin n`. -/
lemma frobNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  change (∑ i, ∑ j, A i j * B i j) ^ 2 ≤ frobNormSq A * frobNormSq B at hcs
  rw [← frobNorm_sq A, ← frobNorm_sq B, ← mul_pow] at hcs
  have hcross : ∑ i : Fin m, ∑ j : Fin n, A i j * B i j ≤ frobNorm A * frobNorm B := by
    have habs : |∑ i : Fin m, ∑ j : Fin n, A i j * B i j| ≤ frobNorm A * frobNorm B := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))]
      exact Real.sqrt_le_sqrt hcs
    exact (le_abs_self _).trans habs
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexp : frobNormSq (A + B) =
        frobNormSq A + frobNormSq B + 2 * ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
      unfold frobNormSq
      have hterm : ∀ i : Fin m, ∑ j : Fin n, ((A + B) i j) ^ 2 =
          ∑ j : Fin n, (A i j) ^ 2 + ∑ j : Fin n, (B i j) ^ 2 + 2 * ∑ j : Fin n, A i j * B i j := fun i => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.add_apply]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, ← frobNorm_sq A, ← frobNorm_sq B]; nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans (le_of_eq (Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))))

lemma frobNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]; exact (frobNorm_add_le A (-B)).trans (by rw [frobNorm_neg])

/-- Submultiplicativity of the Frobenius norm: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_F`. -/
lemma frobNorm_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
    have h1 : frobNormSq (A * B) ≤
        ∑ i : Fin m, ∑ j : Fin n, (∑ t : Fin k, (A i t) ^ 2) * (∑ t : Fin k, (B t j) ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [Matrix.mul_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
            (fun t => A i t) (fun t => B t j)
    have hB : frobNormSq B = ∑ j : Fin n, ∑ t : Fin k, (B t j) ^ 2 := by
      unfold frobNormSq; exact Finset.sum_comm
    have h2 : ∑ i : Fin m, ∑ j : Fin n, (∑ t : Fin k, (A i t) ^ 2) * (∑ t : Fin k, (B t j) ^ 2) =
        frobNormSq A * frobNormSq B := by
      rw [hB]; unfold frobNormSq
      exact (Finset.sum_mul_sum (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin n)))
        (f := fun i => ∑ t : Fin k, (A i t) ^ 2)
        (g := fun j => ∑ t : Fin k, (B t j) ^ 2)).symm
    exact h1.trans h2.le
  unfold frobNorm; rw [← Real.sqrt_mul (frobNormSq_nonneg A)]; exact Real.sqrt_le_sqrt hsq

lemma frobNorm_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : frobNorm (A ^ 2) ≤ (frobNorm A) ^ 2 := by
  rw [sq, sq]; exact frobNorm_mul_le A A
lemma frobNorm_cube_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : frobNorm (A ^ 3) ≤ (frobNorm A) ^ 3 := by
  rw [pow_succ A 2, pow_succ (frobNorm A) 2]
  exact (frobNorm_mul_le (A ^ 2) A).trans (mul_le_mul_of_nonneg_right (frobNorm_sq_le A) (frobNorm_nonneg A))
lemma frobNormSq_eq_sum_gram_diag {B r : ℕ} (U : Matrix (Fin B) (Fin r) ℝ) :
    frobNormSq U = ∑ k : Fin r, (Uᵀ * U) k k := by
  unfold frobNormSq; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma frobNormSq_le_of_gram_defect {B r : ℕ} (U : Matrix (Fin B) (Fin r) ℝ) :
    frobNormSq U ≤ (r : ℝ) + Real.sqrt r * frobNorm (Uᵀ * U - 1) := by
  set E : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U - 1
  have hdiag : frobNormSq U = (r : ℝ) + ∑ k : Fin r, E k k := by
    rw [frobNormSq_eq_sum_gram_diag]
    simp_rw [show ∀ k : Fin r, (Uᵀ * U) k k = (1 : ℝ) + E k k from fun k => by dsimp only [E]; simp [Matrix.sub_apply],
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hdiag]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℝ)) (fun k => E k k)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hdiag_le : ∑ k : Fin r, (E k k) ^ 2 ≤ frobNormSq E :=
    Finset.sum_le_sum fun k _ => Finset.single_le_sum (fun j _ => sq_nonneg (E k j)) (Finset.mem_univ k)
  have hsq : (∑ k : Fin r, E k k) ^ 2 ≤ (Real.sqrt r * frobNorm E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), frobNorm_sq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg r))
  have hsum_le : ∑ k : Fin r, E k k ≤ Real.sqrt r * frobNorm E :=
    (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg E))]
      exact Real.sqrt_le_sqrt hsq)
  linarith

/-- Pure-rotation Euler step (`γ = 0`, unstabilized adversary). -/
def pureRotEulerStep {B r : ℕ} (dt : ℝ) (Ω : Matrix (Fin B) (Fin B) ℝ)
    (U : Matrix (Fin B) (Fin r) ℝ) : Matrix (Fin B) (Fin r) ℝ :=
  factoredPeirceEulerStep dt 0 Ω U

/-- **Exact `γ = 0` Pure-Rotation Gram Expansion:** `U₁ᵀ U₁ = Uᵀ U + dt² (Ω U)ᵀ (Ω U)`. -/
theorem pureRotEulerStep_gram_exact {B r : ℕ} (dt : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω) (U : Matrix (Fin B) (Fin r) ℝ) :
    (pureRotEulerStep dt Ω U)ᵀ * pureRotEulerStep dt Ω U =
      Uᵀ * U + (dt ^ 2) • ((Ω * U)ᵀ * (Ω * U)) := by
  have hstep : pureRotEulerStep dt Ω U = U + dt • (Ω * U) := by
    unfold pureRotEulerStep factoredPeirceEulerStep factoredPeirceRHS; simp
  rw [hstep, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← sq]
  have hcross : Uᵀ * (Ω * U) + (Ω * U)ᵀ * U = 0 := by
    rw [Matrix.transpose_mul, hΩ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel]
  calc Uᵀ * U + dt • (Uᵀ * (Ω * U)) + (dt • ((Ω * U)ᵀ * U) + dt ^ 2 • ((Ω * U)ᵀ * (Ω * U)))
      = Uᵀ * U + dt • (Uᵀ * (Ω * U) + (Ω * U)ᵀ * U) + dt ^ 2 • ((Ω * U)ᵀ * (Ω * U)) := by
          rw [smul_add]; abel
    _ = Uᵀ * U + dt ^ 2 • ((Ω * U)ᵀ * (Ω * U)) := by rw [hcross, smul_zero, add_zero]

/-- Monotone energy drift of unstabilized pure-rotation Euler (`‖U₁‖_F² = ‖U‖_F² + dt² ‖Ω U‖_F² ≥ ‖U‖_F²`). -/
theorem pureRotEulerStep_frobNormSq_exact {B r : ℕ} (dt : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω) (U : Matrix (Fin B) (Fin r) ℝ) :
    frobNormSq (pureRotEulerStep dt Ω U) = frobNormSq U + dt ^ 2 * frobNormSq (Ω * U) ∧
    frobNormSq U ≤ frobNormSq (pureRotEulerStep dt Ω U) := by
  have h1 : frobNormSq (pureRotEulerStep dt Ω U) = frobNormSq U + dt ^ 2 * frobNormSq (Ω * U) := by
    rw [frobNormSq_eq_sum_gram_diag, pureRotEulerStep_gram_exact dt Ω hΩ U]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← frobNormSq_eq_sum_gram_diag]
  exact ⟨h1, by nlinarith [sq_nonneg dt, frobNormSq_nonneg (Ω * U)]⟩

/-- **Unstabilized Pure-Rotation Exponential Blowup Adversary (`γ = 0`):**
For any isotropic skew generator (`Ωᵀ = -Ω`, `Ωᵀ * Ω = ω² • 1`), `G_n = (1 + dt² ω²)^n • G_0`
and `‖U_n‖_F²` exceeds EVERY finite ceiling `M : ℝ`! -/
theorem pureRotEulerStep_isometry_exponential_blowup {B r : ℕ} (dt ω : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω) (hiso : Ωᵀ * Ω = (ω ^ 2) • 1)
    (U : Matrix (Fin B) (Fin r) ℝ) :
    (∀ n : ℕ, ((pureRotEulerStep dt Ω)^[n] U)ᵀ * ((pureRotEulerStep dt Ω)^[n] U) =
      ((1 + dt ^ 2 * ω ^ 2) ^ n) • (Uᵀ * U)) ∧
    (dt ≠ 0 → ω ≠ 0 → 0 < frobNormSq U → ∀ M : ℝ,
      ∃ n : ℕ, M < frobNormSq ((pureRotEulerStep dt Ω)^[n] U)) := by
  have hgram : ∀ n : ℕ, ((pureRotEulerStep dt Ω)^[n] U)ᵀ * ((pureRotEulerStep dt Ω)^[n] U) =
      ((1 + dt ^ 2 * ω ^ 2) ^ n) • (Uᵀ * U) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pureRotEulerStep_gram_exact dt Ω hΩ]
      have hOm : (Ω * (pureRotEulerStep dt Ω)^[m] U)ᵀ * (Ω * (pureRotEulerStep dt Ω)^[m] U) =
          (ω ^ 2) • (((pureRotEulerStep dt Ω)^[m] U)ᵀ * ((pureRotEulerStep dt Ω)^[m] U)) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ωᵀ Ω, hiso,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
      rw [hOm, ih, smul_smul, smul_smul, ← add_smul]
      congr 1; rw [pow_succ]; ring
  refine ⟨hgram, fun hdt hω hUpos M => ?_⟩
  set δ : ℝ := dt ^ 2 * ω ^ 2
  have hδ : 0 < δ := mul_pos (sq_pos_of_ne_zero hdt) (sq_pos_of_ne_zero hω)
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.cast_succ]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg δ)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((max M 0 / frobNormSq U) / δ)
  refine ⟨n, ?_⟩
  have hf : frobNormSq ((pureRotEulerStep dt Ω)^[n] U) = (1 + δ) ^ n * frobNormSq U := by
    rw [frobNormSq_eq_sum_gram_diag, hgram n]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← frobNormSq_eq_sum_gram_diag]
  rw [hf]
  have hn' : max M 0 / frobNormSq U < (n : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hn
  have hlt : max M 0 / frobNormSq U < (1 + δ) ^ n := by linarith [hbern n]
  have hmul : max M 0 < (1 + δ) ^ n * frobNormSq U := by rwa [div_lt_iff₀ hUpos] at hlt
  linarith [le_max_left M 0]

/-- Concrete `2 × 1` Stiefel witness confirming `Ω = !![0, -ω; ω, 0]` blows up under `γ = 0`. -/
theorem skewRot2_blowup_witness (dt ω : ℝ) (hdt : dt ≠ 0) (hω : ω ≠ 0) (M : ℝ) :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := !![0, -ω; ω, 0]
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    Ωᵀ = -Ω ∧ Ωᵀ * Ω = (ω ^ 2) • 1 ∧ U₀ᵀ * U₀ = 1 ∧
    ∃ n : ℕ, M < frobNormSq ((pureRotEulerStep dt Ω)^[n] U₀) := by
  intro Ω U₀
  have hΩ : Ωᵀ = -Ω := by ext i j; fin_cases i <;> fin_cases j <;> simp [Ω]
  have hiso : Ωᵀ * Ω = (ω ^ 2) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω, Matrix.mul_apply, sq]
  have hU0 : U₀ᵀ * U₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U₀, Matrix.mul_apply]
  have hpos : 0 < frobNormSq U₀ := by rw [frobNormSq_eq_sum_gram_diag, hU0]; norm_num
  exact ⟨hΩ, hiso, hU0, (pureRotEulerStep_isometry_exponential_blowup dt ω Ω hΩ hiso U₀).2 hdt hω hpos M⟩

end FrobeniusAndPureRotAdversary

/-! ## Section 2: Exact Multi-Rank Discrete Gram Recursion, `D4` Iterates & Rank-1 Stiefel Tube -/

section DiscreteGramRecursionAndRankOneTube

/-- **Exact `D4` `S_B` Equivariance Across ALL `N : ℕ` Discrete Euler Iterates:** -/
theorem permRows_factoredPeirceEulerStep_iterate_equivariant {B r : ℕ}
    (σ : Equiv.Perm (Fin B)) (dt γ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (U : Matrix (Fin B) (Fin r) ℝ) (N : ℕ) :
    (factoredPeirceEulerStep dt γ (permConj σ Ω))^[N] (permRows σ U) =
      permRows σ ((factoredPeirceEulerStep dt γ Ω)^[N] U) := by
  induction N with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      permRows_factoredPeirceEulerStep_equivariant]

/-- **Exact Multi-Rank Discrete Gram Expansion (`factoredPeirceEulerStep`):** -/
theorem factoredPeirceEulerStep_gram_exact {B r : ℕ} (dt γ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω) (U : Matrix (Fin B) (Fin r) ℝ) :
    let G := Uᵀ * U
    let K := (3 : ℝ) • G - (2 : ℝ) • (G ^ 2) - 1
    let U₁ := factoredPeirceEulerStep dt γ Ω U
    U₁ᵀ * U₁ = G + (dt * γ) • (G * K) +
      (dt ^ 2) • (((γ ^ 2 / 4 : ℝ) • (K * G * K)) +
        ((γ / 2 : ℝ) • (K * (Uᵀ * Ω * U) - (Uᵀ * Ω * U) * K)) +
        (Ω * U)ᵀ * (Ω * U)) := by
  intro G K U₁
  have hG_sym : Gᵀ = G := by dsimp only [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG2_sym : (G ^ 2)ᵀ = G ^ 2 := by rw [sq, Matrix.transpose_mul, hG_sym]
  have hK_sym : Kᵀ = K := by
    dsimp only [K]
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, hG_sym, hG2_sym]
  have hKG_comm : K * G = G * K := by
    have hG3 : G ^ 2 * G = G * G ^ 2 := by rw [sq, Matrix.mul_assoc]
    dsimp only [K]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hG3]
  set W : Matrix (Fin B) (Fin r) ℝ := (γ / 2) • (U * K)
  set R : Matrix (Fin B) (Fin r) ℝ := Ω * U
  have hU1 : U₁ = U + dt • (W + R) := rfl
  have hlin_R : Uᵀ * R + Rᵀ * U = 0 := by
    dsimp only [R]; rw [Matrix.transpose_mul, hΩ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel]
  have hlin_W : Uᵀ * W + Wᵀ * U = γ • (G * K) := by
    have h1 : Uᵀ * W = (γ / 2) • (G * K) := by dsimp only [W, G]; rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    have h2 : Wᵀ * U = (γ / 2) • (G * K) := by
      dsimp only [W]; rw [Matrix.transpose_smul, Matrix.transpose_mul, hK_sym, Matrix.smul_mul,
        Matrix.mul_assoc, show Uᵀ * U = G from rfl, hKG_comm]
    rw [h1, h2, ← add_smul, add_halves]
  have hWW : Wᵀ * W = (γ ^ 2 / 4 : ℝ) • (K * G * K) := by
    dsimp only [W, G]; rw [Matrix.transpose_smul, Matrix.transpose_mul, hK_sym, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U K, ← Matrix.mul_assoc K (Uᵀ * U) K]; congr 1; ring
  have hWR : Wᵀ * R + Rᵀ * W = (γ / 2 : ℝ) • (K * (Uᵀ * Ω * U) - (Uᵀ * Ω * U) * K) := by
    have h1 : Wᵀ * R = (γ / 2 : ℝ) • (K * (Uᵀ * Ω * U)) := by
      dsimp only [W, R]; rw [Matrix.transpose_smul, Matrix.transpose_mul, hK_sym, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    have h2 : Rᵀ * W = -((γ / 2 : ℝ) • ((Uᵀ * Ω * U) * K)) := by
      dsimp only [W, R]; rw [Matrix.transpose_mul, hΩ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    rw [h1, h2, ← sub_eq_add_neg, ← smul_sub]
  rw [hU1, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
  have hlin : Uᵀ * (W + R) + (W + R)ᵀ * U = γ • (G * K) := by
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    calc Uᵀ * W + Uᵀ * R + (Wᵀ * U + Rᵀ * U) = (Uᵀ * W + Wᵀ * U) + (Uᵀ * R + Rᵀ * U) := by abel
      _ = γ • (G * K) := by rw [hlin_W, hlin_R, add_zero]
  have hquad : (W + R)ᵀ * (W + R) = (γ ^ 2 / 4 : ℝ) • (K * G * K) +
      (γ / 2 : ℝ) • (K * (Uᵀ * Ω * U) - (Uᵀ * Ω * U) * K) + Rᵀ * R := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    calc Wᵀ * W + Wᵀ * R + (Rᵀ * W + Rᵀ * R) = Wᵀ * W + (Wᵀ * R + Rᵀ * W) + Rᵀ * R := by abel
      _ = _ := by rw [hWW, hWR]
  calc G + dt • (Uᵀ * (W + R)) + (dt • ((W + R)ᵀ * U) + dt ^ 2 • ((W + R)ᵀ * (W + R)))
      = G + dt • (Uᵀ * (W + R) + (W + R)ᵀ * U) + dt ^ 2 • ((W + R)ᵀ * (W + R)) := by rw [smul_add]; abel
    _ = G + (dt * γ) • (G * K) + dt ^ 2 • ((W + R)ᵀ * (W + R)) := by rw [hlin, smul_smul]
    _ = _ := by rw [hquad]

/-- **Exact Rank-1 Scalar Gram Recursion (`r = 1`):**
`s₁ = s * (1 + (dt γ / 2)(3s - 2s² - 1))² + dt² ‖Ω u‖²` identically. -/
theorem rankOne_eulerStep_normSq_exact {B : ℕ} (dt γ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω) (U : Matrix (Fin B) (Fin 1) ℝ) :
    let s := frobNormSq U
    let U₁ := factoredPeirceEulerStep dt γ Ω U
    frobNormSq U₁ = s * (1 + (dt * γ / 2) * (3 * s - 2 * s ^ 2 - 1)) ^ 2 +
      dt ^ 2 * frobNormSq (Ω * U) := by
  intro s U₁
  set G : Matrix (Fin 1) (Fin 1) ℝ := Uᵀ * U
  set K : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • G - (2 : ℝ) • (G ^ 2) - 1
  have hs : G 0 0 = s := by
    dsimp only [G, s]; rw [frobNormSq_eq_sum_gram_diag, Fin.sum_univ_one]
  have hG2 : (G ^ 2) 0 0 = s ^ 2 := by rw [sq, Matrix.mul_apply, Fin.sum_univ_one, hs]; ring
  have hK0 : K 0 0 = 3 * s - 2 * s ^ 2 - 1 := by
    dsimp only [K]; simp [hs, hG2]
  have hGK0 : (G * K) 0 0 = s * (3 * s - 2 * s ^ 2 - 1) := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, hs, hK0]
  have hKGK0 : (K * G * K) 0 0 = s * (3 * s - 2 * s ^ 2 - 1) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, hs, hK0]; ring
  have hcomm0 : (K * (Uᵀ * Ω * U) - (Uᵀ * Ω * U) * K) 0 0 = 0 := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]; ring
  have hq0 : ((Ω * U)ᵀ * (Ω * U)) 0 0 = frobNormSq (Ω * U) := by
    rw [frobNormSq_eq_sum_gram_diag, Fin.sum_univ_one]
  have h1 : (U₁ᵀ * U₁) 0 0 =
      G 0 0 + (dt * γ) * (G * K) 0 0 +
      dt ^ 2 * ((γ ^ 2 / 4 : ℝ) * (K * G * K) 0 0 +
        (γ / 2 : ℝ) * (K * (Uᵀ * Ω * U) - (Uᵀ * Ω * U) * K) 0 0 +
        ((Ω * U)ᵀ * (Ω * U)) 0 0) := by
    have hmat := factoredPeirceEulerStep_gram_exact dt γ Ω hΩ U
    exact congrFun (congrFun hmat 0) 0
  have hf1 : frobNormSq U₁ = (U₁ᵀ * U₁) 0 0 := by
    rw [frobNormSq_eq_sum_gram_diag, Fin.sum_univ_one]
  rw [hf1, h1, hs, hGK0, hKGK0, hcomm0, hq0]
  ring

/-- **Rank-1 One-Step Contraction & Forward-Invariant Stiefel Tube (`|s - 1| ≤ 1/8`, `dt γ ≤ 1/2`):** -/
theorem rankOne_stiefel_tube_contraction_and_invariant
    (dt γ ω ρ s q : ℝ)
    (hdt : 0 ≤ dt) (hγ : 0 < γ) (_hω : 0 ≤ ω) (_hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 8)
    (hh : dt * γ ≤ 1 / 2) (hs : |s - 1| ≤ ρ) (hq0 : 0 ≤ q) (hq : q ≤ ω ^ 2 * s) :
    let s₁ := s * (1 + (dt * γ / 2) * (3 * s - 2 * s ^ 2 - 1)) ^ 2 + dt ^ 2 * q
    |s₁ - 1| ≤ (1 - dt * γ / 2) * |s - 1| + (9 / 8 : ℝ) * dt ^ 2 * ω ^ 2 ∧
    ((9 / 8 : ℝ) * dt ^ 2 * ω ^ 2 ≤ (dt * γ / 2) * ρ → |s₁ - 1| ≤ ρ) := by
  intro s₁
  set e : ℝ := s - 1
  set h : ℝ := dt * γ
  have he : |e| ≤ 1 / 8 := hs.trans hρ
  have he_b := abs_le.mp he
  have hh0 : 0 ≤ h := mul_nonneg hdt hγ.le
  set c : ℝ := 1 - h * (1 + 3 * e + 2 * e ^ 2) + (h ^ 2 / 4) * e * (1 + e) * (1 + 2 * e) ^ 2
  have hfac : s * (1 + (h / 2) * (3 * s - 2 * s ^ 2 - 1)) ^ 2 - 1 = e * c := by
    have hs_eq : s = 1 + e := by dsimp only [e]; ring
    rw [hs_eq]; dsimp only [c]; ring
  have hpoly_lo : 5 / 8 ≤ 1 + 3 * e + 2 * e ^ 2 := by nlinarith [sq_nonneg e]
  have hpoly_hi : 1 + 3 * e + 2 * e ^ 2 ≤ 3 / 2 := by nlinarith
  have hterm_abs : |(1 + e) * (1 + 2 * e) ^ 2| ≤ 2 := by
    have hnn : 0 ≤ (1 + e) * (1 + 2 * e) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    have h1 : (1 + 2 * e) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hquad_abs : |(h ^ 2 / 4) * e * (1 + e) * (1 + 2 * e) ^ 2| ≤ h / 32 := by
    rw [show (h ^ 2 / 4) * e * (1 + e) * (1 + 2 * e) ^ 2 = (h ^ 2 / 4) * e * ((1 + e) * (1 + 2 * e) ^ 2) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 4)]
    have h1 : |e| * |(1 + e) * (1 + 2 * e) ^ 2| ≤ (1 / 8) * 2 := mul_le_mul he hterm_abs (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ h ^ 2 / 4)
    have h3 : h ^ 2 ≤ (1 / 2) * h := by nlinarith
    nlinarith
  have hquad_b := abs_le.mp hquad_abs
  have hc_nn : 0 ≤ c := by dsimp only [c]; nlinarith
  have hc_le : c ≤ 1 - h / 2 := by dsimp only [c]; nlinarith
  have hq_le : q ≤ (9 / 8 : ℝ) * ω ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith [he_b.2] : s ≤ 9 / 8) (sq_nonneg ω); linarith
  have hmain : |s₁ - 1| ≤ (1 - h / 2) * |e| + (9 / 8 : ℝ) * dt ^ 2 * ω ^ 2 := by
    rw [show s₁ - 1 = e * c + dt ^ 2 * q by dsimp only [s₁]; linarith [hfac]]
    calc |e * c + dt ^ 2 * q| ≤ |e * c| + |dt ^ 2 * q| := abs_add_le _ _
      _ = |e| * c + dt ^ 2 * q := by rw [abs_mul, abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg (sq_nonneg dt), abs_of_nonneg hq0]
      _ ≤ |e| * (1 - h / 2) + dt ^ 2 * ((9 / 8 : ℝ) * ω ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hc_le (abs_nonneg e)) (mul_le_mul_of_nonneg_left hq_le (sq_nonneg dt))
      _ = (1 - h / 2) * |e| + (9 / 8 : ℝ) * dt ^ 2 * ω ^ 2 := by ring
  refine ⟨hmain, fun hstep => ?_⟩
  linarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 - h / 2)]

/-- **Rank-1 All-Time Stiefel Tube Invariance (`∀ N : ℕ`):** -/
theorem rankOne_stiefel_tube_all_N {B : ℕ} (dt γ ω ρ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω)
    (hdt : 0 ≤ dt) (hγ : 0 < γ) (hω : 0 ≤ ω) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 8)
    (hh : dt * γ ≤ 1 / 2) (hstep : (9 / 8 : ℝ) * dt ^ 2 * ω ^ 2 ≤ (dt * γ / 2) * ρ)
    (hop : ∀ U : Matrix (Fin B) (Fin 1) ℝ, frobNormSq (Ω * U) ≤ ω ^ 2 * frobNormSq U)
    (U₀ : Matrix (Fin B) (Fin 1) ℝ) (h0 : |frobNormSq U₀ - 1| ≤ ρ) :
    ∀ N : ℕ, |frobNormSq ((factoredPeirceEulerStep dt γ Ω)^[N] U₀) - 1| ≤ ρ := by
  intro N; induction N with
  | zero => exact h0
  | succ m ih =>
    rw [Function.iterate_succ_apply', rankOne_eulerStep_normSq_exact dt γ Ω hΩ]
    exact (rankOne_stiefel_tube_contraction_and_invariant dt γ ω ρ _ _ hdt hγ hω hρ0 hρ hh ih
      (frobNormSq_nonneg _) (hop _)).2 hstep

end DiscreteGramRecursionAndRankOneTube

/-! ## Section 3: General Multi-Rank (`r ≥ 1`) Frobenius Stiefel-Tube Invariance (`N → ∞`) -/

section MultiRankStiefelTube

private lemma multirank_gram_error_split {B r : ℕ} (dt γ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω) (U : Matrix (Fin B) (Fin r) ℝ) :
    let G : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U
    let E : Matrix (Fin r) (Fin r) ℝ := G - 1
    let K : Matrix (Fin r) (Fin r) ℝ := (3 : ℝ) • G - (2 : ℝ) • (G ^ 2) - 1
    let C : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ω * U
    let h : ℝ := dt * γ
    let U₁ := factoredPeirceEulerStep dt γ Ω U
    K = -E - (2 : ℝ) • (E ^ 2) ∧
    U₁ᵀ * U₁ - 1 =
      ((1 - h) • E + (-(h • ((3 : ℝ) • (E ^ 2) + (2 : ℝ) • (E ^ 3))))) +
      ((h ^ 2 / 4 : ℝ) • (K * G * K) + ((h * dt / 2 : ℝ) • (K * C - C * K))) +
      (dt ^ 2) • ((Ω * U)ᵀ * (Ω * U)) := by
  intro G E K C h U₁
  have hG_eq : G = 1 + E := by dsimp only [E]; abel
  have hG2 : G ^ 2 = 1 + (2 : ℝ) • E + E ^ 2 := by
    rw [hG_eq, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, ← sq, show (2 : ℝ) • E = E + E by module]; abel
  have hK_eq : K = -E - (2 : ℝ) • (E ^ 2) := by
    dsimp only [K]; rw [hG2, hG_eq]; module
  have hGK_eq : G * K = -E - (3 : ℝ) • (E ^ 2) - (2 : ℝ) • (E ^ 3) := by
    rw [hG_eq, hK_eq, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.mul_smul, ← sq, ← pow_succ']; module
  refine ⟨hK_eq, ?_⟩
  have hrec := factoredPeirceEulerStep_gram_exact dt γ Ω hΩ U
  have h1 : U₁ᵀ * U₁ - 1 = E + h • (G * K) +
      (dt ^ 2) • (((γ ^ 2 / 4 : ℝ) • (K * G * K)) +
        ((γ / 2 : ℝ) • (K * C - C * K)) + (Ω * U)ᵀ * (Ω * U)) := by
    dsimp only [E, h, K, G, C, U₁] at hrec ⊢; rw [hrec]; abel
  have hc1 : dt ^ 2 * (γ ^ 2 / 4) = h ^ 2 / 4 := by dsimp only [h]; ring
  have hc2 : dt ^ 2 * (γ / 2) = h * dt / 2 := by dsimp only [h]; ring
  rw [h1, hGK_eq, smul_add, smul_add, smul_smul, smul_smul, hc1, hc2]; module

private lemma multirank_poly_and_comm_bounds {r : ℕ} (dt h M_C : ℝ)
    (G E K C : Matrix (Fin r) (Fin r) ℝ)
    (hdt : 0 ≤ dt) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    (hG_eq : G = 1 + E) (hK_eq : K = -E - (2 : ℝ) • (E ^ 2))
    (hE_le : frobNorm E ≤ 1 / 12) (hC_le : frobNorm C ≤ M_C) (hcomm : dt * M_C ≤ 3 / 16) :
    frobNorm ((1 - h) • E) = (1 - h) * frobNorm E ∧
    frobNorm (-(h • ((3 : ℝ) • (E ^ 2) + (2 : ℝ) • (E ^ 3)))) ≤ (19 / 72 : ℝ) * h * frobNorm E ∧
    frobNorm ((h ^ 2 / 4 : ℝ) • (K * G * K)) ≤ (1 / 64 : ℝ) * h * frobNorm E ∧
    frobNorm ((h * dt / 2 : ℝ) • (K * C - C * K)) ≤ (7 / 32 : ℝ) * h * frobNorm E := by
  have hE_nn : 0 ≤ frobNorm E := frobNorm_nonneg E
  have hK_le : frobNorm K ≤ (7 / 6 : ℝ) * frobNorm E := by
    rw [hK_eq]
    have h1 : frobNorm (-E - (2 : ℝ) • (E ^ 2)) ≤ frobNorm E + 2 * (frobNorm E) ^ 2 := by
      have ha := frobNorm_sub_le (-E) ((2 : ℝ) • (E ^ 2))
      rw [frobNorm_neg, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
      linarith [frobNorm_sq_le E]
    nlinarith
  have hKGK_le : frobNorm (K * G * K) ≤ (637 / 5184 : ℝ) * frobNorm E := by
    rw [show K * G * K = K * K + K * E * K by rw [hG_eq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]]
    have h1 : frobNorm (K * K + K * E * K) ≤ (frobNorm K) ^ 2 * (1 + frobNorm E) := by
      have hKK := frobNorm_mul_le K K
      have hKEK := (frobNorm_mul_le (K * E) K).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le K E) (frobNorm_nonneg K))
      nlinarith [frobNorm_add_le (K * K) (K * E * K), frobNorm_nonneg K]
    have h2 : (frobNorm K) ^ 2 * (1 + frobNorm E) ≤ ((7 / 6 : ℝ) * frobNorm E) ^ 2 * (13 / 12 : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg K) hK_le 2) (by linarith) (by positivity) (by positivity)
    exact h1.trans (h2.trans (by nlinarith))
  refine ⟨by rw [frobNorm_smul, abs_of_nonneg (by linarith)], ?_, ?_, ?_⟩
  · rw [frobNorm_neg, frobNorm_smul, abs_of_nonneg hh0]
    have htri : frobNorm ((3 : ℝ) • (E ^ 2) + (2 : ℝ) • (E ^ 3)) ≤ 3 * (frobNorm E) ^ 2 + 2 * (frobNorm E) ^ 3 := by
      have ha := frobNorm_add_le ((3 : ℝ) • (E ^ 2)) ((2 : ℝ) • (E ^ 3))
      rw [frobNorm_smul, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
      linarith [frobNorm_sq_le E, frobNorm_cube_le E]
    have hpoly : 3 * (frobNorm E) ^ 2 + 2 * (frobNorm E) ^ 3 ≤ (19 / 72 : ℝ) * frobNorm E := by
      have hsq : (frobNorm E) ^ 2 ≤ (1 / 12 : ℝ) * frobNorm E := by nlinarith
      have hcu : (frobNorm E) ^ 3 ≤ (1 / 144 : ℝ) * frobNorm E := by rw [pow_succ]; nlinarith
      nlinarith
    linarith [mul_le_mul_of_nonneg_left (htri.trans hpoly) hh0]
  · rw [frobNorm_smul, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hKGK_le (by positivity : 0 ≤ h ^ 2 / 4)
    have h2 : h ^ 2 ≤ (1 / 2) * h := by nlinarith
    nlinarith
  · rw [frobNorm_smul, abs_of_nonneg (by positivity)]
    have hcomm_n : frobNorm (K * C - C * K) ≤ 2 * (((7 / 6 : ℝ) * frobNorm E) * M_C) := by
      have h1 : frobNorm (K * C - C * K) ≤ 2 * frobNorm K * frobNorm C := by
        linarith [frobNorm_sub_le (K * C) (C * K), frobNorm_mul_le K C, frobNorm_mul_le C K]
      linarith [mul_le_mul hK_le hC_le (frobNorm_nonneg C) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hcomm_n (by positivity : 0 ≤ h * dt / 2)
    have h2 : (h * dt / 2) * (2 * (((7 / 6 : ℝ) * frobNorm E) * M_C)) =
        ((7 / 6 : ℝ) * h * frobNorm E) * (dt * M_C) := by ring
    linarith [mul_le_mul_of_nonneg_left hcomm (by positivity : 0 ≤ (7 / 6 : ℝ) * h * frobNorm E)]

/-- **Multi-Rank (`r ≥ 1`) One-Step Frobenius Gram-Tube Contraction:**
`‖G₁ - I_r‖_F ≤ (1 - dt γ / 2) ‖G - I_r‖_F + dt² ω² (r + √r ρ)`. -/
theorem multirank_stiefel_tube_one_step {B r : ℕ} (dt γ ω ρ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω)
    (hdt : 0 ≤ dt) (hγ : 0 < γ) (hω : 0 ≤ ω) (_hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 12)
    (hh : dt * γ ≤ 1 / 2)
    (hop : ∀ U : Matrix (Fin B) (Fin r) ℝ, frobNormSq (Ω * U) ≤ ω ^ 2 * frobNormSq U)
    (hcomm : dt * ω * ((r : ℝ) + Real.sqrt r * ρ) ≤ 3 / 16)
    (U : Matrix (Fin B) (Fin r) ℝ) (hU : frobNorm (Uᵀ * U - 1) ≤ ρ) :
    let U₁ := factoredPeirceEulerStep dt γ Ω U
    frobNorm (U₁ᵀ * U₁ - 1) ≤
      (1 - dt * γ / 2) * frobNorm (Uᵀ * U - 1) + dt ^ 2 * ω ^ 2 * ((r : ℝ) + Real.sqrt r * ρ) := by
  intro U₁
  set G : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U
  set E : Matrix (Fin r) (Fin r) ℝ := G - 1
  set K : Matrix (Fin r) (Fin r) ℝ := (3 : ℝ) • G - (2 : ℝ) • (G ^ 2) - 1
  set C : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ω * U
  set h : ℝ := dt * γ
  have hh0 : 0 ≤ h := mul_nonneg hdt hγ.le
  have hG_eq : G = 1 + E := by dsimp only [E]; abel
  obtain ⟨hK_eq, hsplit⟩ := multirank_gram_error_split dt γ Ω hΩ U
  change K = -E - (2 : ℝ) • (E ^ 2) at hK_eq
  change U₁ᵀ * U₁ - 1 =
      ((1 - h) • E + (-(h • ((3 : ℝ) • (E ^ 2) + (2 : ℝ) • (E ^ 3))))) +
      ((h ^ 2 / 4 : ℝ) • (K * G * K) + ((h * dt / 2 : ℝ) • (K * C - C * K))) +
      (dt ^ 2) • ((Ω * U)ᵀ * (Ω * U)) at hsplit
  have hU_sq : frobNormSq U ≤ (r : ℝ) + Real.sqrt r * ρ :=
    (frobNormSq_le_of_gram_defect U).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg _)))
  have hOmU_le : frobNorm (Ω * U) ≤ ω * frobNorm U := by
    unfold frobNorm; rw [← Real.sqrt_sq hω, ← Real.sqrt_mul (sq_nonneg ω)]
    exact Real.sqrt_le_sqrt (hop U)
  have hC_le : frobNorm C ≤ ω * ((r : ℝ) + Real.sqrt r * ρ) := by
    have hC1 : frobNorm C ≤ frobNorm Uᵀ * frobNorm (Ω * U) := by
      dsimp only [C]; rw [Matrix.mul_assoc]; exact frobNorm_mul_le Uᵀ (Ω * U)
    calc frobNorm C ≤ frobNorm U * (ω * frobNorm U) := by
          rw [frobNorm_transpose] at hC1
          exact hC1.trans (mul_le_mul_of_nonneg_left hOmU_le (frobNorm_nonneg U))
      _ = ω * frobNormSq U := by rw [← frobNorm_sq U]; ring
      _ ≤ ω * ((r : ℝ) + Real.sqrt r * ρ) := mul_le_mul_of_nonneg_left hU_sq hω
  have hRot_le : frobNorm ((Ω * U)ᵀ * (Ω * U)) ≤ ω ^ 2 * ((r : ℝ) + Real.sqrt r * ρ) := by
    calc frobNorm ((Ω * U)ᵀ * (Ω * U)) ≤ frobNorm (Ω * U)ᵀ * frobNorm (Ω * U) := frobNorm_mul_le _ _
      _ = frobNormSq (Ω * U) := by rw [frobNorm_transpose, ← sq, frobNorm_sq]
      _ ≤ ω ^ 2 * frobNormSq U := hop U
      _ ≤ ω ^ 2 * ((r : ℝ) + Real.sqrt r * ρ) := mul_le_mul_of_nonneg_left hU_sq (sq_nonneg ω)
  obtain ⟨hB1, hB2, hB3, hB4⟩ := multirank_poly_and_comm_bounds dt h (ω * ((r : ℝ) + Real.sqrt r * ρ))
    G E K C hdt hh0 hh hG_eq hK_eq (hU.trans hρ) hC_le (by linarith)
  have hB5 : frobNorm ((dt ^ 2) • ((Ω * U)ᵀ * (Ω * U))) ≤ dt ^ 2 * ω ^ 2 * ((r : ℝ) + Real.sqrt r * ρ) := by
    rw [frobNorm_smul, abs_of_nonneg (sq_nonneg dt)]
    linarith [mul_le_mul_of_nonneg_left hRot_le (sq_nonneg dt)]
  rw [hsplit]
  set T1 := (1 - h) • E
  set T2 := -(h • ((3 : ℝ) • (E ^ 2) + (2 : ℝ) • (E ^ 3)))
  set T3 := (h ^ 2 / 4 : ℝ) • (K * G * K)
  set T4 := (h * dt / 2 : ℝ) • (K * C - C * K)
  set T5 := (dt ^ 2) • ((Ω * U)ᵀ * (Ω * U))
  have h1 := (frobNorm_add_le ((T1 + T2) + (T3 + T4)) T5).trans
    (add_le_add ((frobNorm_add_le (T1 + T2) (T3 + T4)).trans
      (add_le_add (frobNorm_add_le T1 T2) (frobNorm_add_le T3 T4))) le_rfl)
  have hsum : ((1 - h) * frobNorm E + (19 / 72 : ℝ) * h * frobNorm E) +
      ((1 / 64 : ℝ) * h * frobNorm E + (7 / 32 : ℝ) * h * frobNorm E) ≤ (1 - h / 2) * frobNorm E := by
    have hnn : 0 ≤ h * frobNorm E := mul_nonneg hh0 (frobNorm_nonneg E)
    have hdiff : (1 - h / 2) * frobNorm E - (((1 - h) * frobNorm E + (19 / 72 : ℝ) * h * frobNorm E) +
        ((1 / 64 : ℝ) * h * frobNorm E + (7 / 32 : ℝ) * h * frobNorm E)) = (1 / 576 : ℝ) * (h * frobNorm E) := by ring
    linarith
  have htot : ((frobNorm T1 + frobNorm T2) + (frobNorm T3 + frobNorm T4)) + frobNorm T5 ≤
      (((1 - h) * frobNorm E + (19 / 72 : ℝ) * h * frobNorm E) + ((1 / 64 : ℝ) * h * frobNorm E + (7 / 32 : ℝ) * h * frobNorm E)) +
      dt ^ 2 * ω ^ 2 * ((r : ℝ) + Real.sqrt r * ρ) :=
    add_le_add (add_le_add (add_le_add hB1.le hB2) (add_le_add hB3 hB4)) hB5
  exact h1.trans (htot.trans (add_le_add hsum le_rfl))

/-- **Multi-Rank (`r ≥ 1`) All-Time Frobenius Stiefel-Tube Invariance (`∀ N : ℕ`):** -/
theorem multirank_stiefel_tube_all_N {B r : ℕ} (dt γ ω ρ : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ) (hΩ : Ωᵀ = -Ω)
    (hdt : 0 ≤ dt) (hγ : 0 < γ) (hω : 0 ≤ ω) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 12)
    (hh : dt * γ ≤ 1 / 2)
    (hop : ∀ U : Matrix (Fin B) (Fin r) ℝ, frobNormSq (Ω * U) ≤ ω ^ 2 * frobNormSq U)
    (hcomm : dt * ω * ((r : ℝ) + Real.sqrt r * ρ) ≤ 3 / 16)
    (htube : dt ^ 2 * ω ^ 2 * ((r : ℝ) + Real.sqrt r * ρ) ≤ (dt * γ / 2) * ρ)
    (U₀ : Matrix (Fin B) (Fin r) ℝ) (h0 : frobNorm (U₀ᵀ * U₀ - 1) ≤ ρ) :
    ∀ N : ℕ,
      frobNorm (((factoredPeirceEulerStep dt γ Ω)^[N] U₀)ᵀ *
        ((factoredPeirceEulerStep dt γ Ω)^[N] U₀) - 1) ≤ ρ := by
  intro N; induction N with
  | zero => exact h0
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep := multirank_stiefel_tube_one_step dt γ ω ρ Ω hΩ hdt hγ hω hρ0 hρ hh hop hcomm _ ih
    have h1 : (1 - dt * γ / 2) * frobNorm (((factoredPeirceEulerStep dt γ Ω)^[m] U₀)ᵀ *
        ((factoredPeirceEulerStep dt γ Ω)^[m] U₀) - 1) ≤ (1 - dt * γ / 2) * ρ :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    linarith

end MultiRankStiefelTube

/-! ## Section 4: Discrete Grönwall Stability & `D3` `G → 2G → 4G` Euler Cauchy Contraction (`≤ 0.60`) -/

section DiscreteGronwallAndD3Cauchy

/-- **Discrete Grönwall Global Error Bound:** `e N ≤ ((1 + α)^N - 1) / α * β`. -/
theorem discrete_gronwall_bound (α β : ℝ) (hα : 0 < α) (_hβ : 0 ≤ β)
    (e : ℕ → ℝ) (h0 : e 0 = 0) (hstep : ∀ k : ℕ, e (k + 1) ≤ (1 + α) * e k + β) :
    ∀ N : ℕ, e N ≤ (((1 + α) ^ N - 1) / α) * β := by
  intro N; induction N with
  | zero => simp [h0]
  | succ m ih =>
    have h1 : (1 + α) * e m ≤ (1 + α) * ((((1 + α) ^ m - 1) / α) * β) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h2 : (1 + α) * ((((1 + α) ^ m - 1) / α) * β) + β =
        (((1 + α) ^ (m + 1) - 1) / α) * β := by
      rw [pow_succ]; field_simp [hα.ne']; ring
    linarith [hstep m]

/-- **Explicit Discrete Frobenius Lipschitz Stability of `factoredPeirceEulerStep` on Any Ball `‖U‖_F ≤ R`:** -/
theorem factoredPeirceEulerStep_lipschitz_on_ball {B r : ℕ} (dt γ ω R : ℝ)
    (Ω : Matrix (Fin B) (Fin B) ℝ)
    (hdt : 0 ≤ dt) (hγ : 0 ≤ γ) (hω : 0 ≤ ω) (hR : 0 ≤ R)
    (hop : ∀ X : Matrix (Fin B) (Fin r) ℝ, frobNormSq (Ω * X) ≤ ω ^ 2 * frobNormSq X)
    (U V : Matrix (Fin B) (Fin r) ℝ) (hU : frobNorm U ≤ R) (hV : frobNorm V ≤ R) :
    frobNorm (factoredPeirceEulerStep dt γ Ω U - factoredPeirceEulerStep dt γ Ω V) ≤
      (1 + dt * (ω + (γ / 2) * (1 + 9 * R ^ 2 + 10 * R ^ 4))) * frobNorm (U - V) := by
  set D : Matrix (Fin B) (Fin r) ℝ := U - V
  set GU : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U
  set GV : Matrix (Fin r) (Fin r) ℝ := Vᵀ * V
  have hD_nn : 0 ≤ frobNorm D := frobNorm_nonneg D
  have hGU_le : frobNorm GU ≤ R ^ 2 :=
    (frobNorm_mul_le Uᵀ U).trans (by rw [frobNorm_transpose, ← sq]; exact pow_le_pow_left₀ (frobNorm_nonneg U) hU 2)
  have hGV_le : frobNorm GV ≤ R ^ 2 :=
    (frobNorm_mul_le Vᵀ V).trans (by rw [frobNorm_transpose, ← sq]; exact pow_le_pow_left₀ (frobNorm_nonneg V) hV 2)
  have hdG_le : frobNorm (GU - GV) ≤ 2 * R * frobNorm D := by
    rw [show GU - GV = Dᵀ * U + Vᵀ * D by dsimp only [GU, GV, D]; rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel]
    have h2 : frobNorm (Dᵀ * U) ≤ R * frobNorm D :=
      (frobNorm_mul_le Dᵀ U).trans (by rw [frobNorm_transpose, mul_comm]; exact mul_le_mul_of_nonneg_right hU hD_nn)
    have h3 : frobNorm (Vᵀ * D) ≤ R * frobNorm D :=
      (frobNorm_mul_le Vᵀ D).trans (by rw [frobNorm_transpose]; exact mul_le_mul_of_nonneg_right hV hD_nn)
    linarith [frobNorm_add_le (Dᵀ * U) (Vᵀ * D)]
  have hdUG : frobNorm (U * GU - V * GV) ≤ 3 * R ^ 2 * frobNorm D := by
    rw [show U * GU - V * GV = D * GU + V * (GU - GV) by dsimp only [D]; rw [Matrix.sub_mul, Matrix.mul_sub]; abel]
    have h1 := (frobNorm_mul_le D GU).trans (mul_le_mul_of_nonneg_left hGU_le hD_nn)
    have h2 := (frobNorm_mul_le V (GU - GV)).trans (mul_le_mul hV hdG_le (frobNorm_nonneg _) hR)
    linarith [frobNorm_add_le (D * GU) (V * (GU - GV))]
  have hdG2 : frobNorm (GU ^ 2 - GV ^ 2) ≤ 4 * R ^ 3 * frobNorm D := by
    rw [show GU ^ 2 - GV ^ 2 = (GU - GV) * GU + GV * (GU - GV) by rw [sq, sq, Matrix.sub_mul, Matrix.mul_sub]; abel]
    have h1 := (frobNorm_mul_le (GU - GV) GU).trans (mul_le_mul hdG_le hGU_le (frobNorm_nonneg _) (by positivity))
    have h2 := (frobNorm_mul_le GV (GU - GV)).trans (mul_le_mul hGV_le hdG_le (frobNorm_nonneg _) (by positivity))
    linarith [frobNorm_add_le ((GU - GV) * GU) (GV * (GU - GV))]
  have hdUG2 : frobNorm (U * GU ^ 2 - V * GV ^ 2) ≤ 5 * R ^ 4 * frobNorm D := by
    rw [show U * GU ^ 2 - V * GV ^ 2 = D * GU ^ 2 + V * (GU ^ 2 - GV ^ 2) by dsimp only [D]; rw [Matrix.sub_mul, Matrix.mul_sub]; abel]
    have hGU2 : frobNorm (GU ^ 2) ≤ R ^ 4 :=
      (frobNorm_sq_le GU).trans (by have := pow_le_pow_left₀ (frobNorm_nonneg GU) hGU_le 2; linarith [show (R ^ 2) ^ 2 = R ^ 4 by ring])
    have h1 := (frobNorm_mul_le D (GU ^ 2)).trans (mul_le_mul_of_nonneg_left hGU2 hD_nn)
    have h2 := (frobNorm_mul_le V (GU ^ 2 - GV ^ 2)).trans (mul_le_mul hV hdG2 (frobNorm_nonneg _) hR)
    linarith [frobNorm_add_le (D * GU ^ 2) (V * (GU ^ 2 - GV ^ 2))]
  have hOmD : frobNorm (Ω * D) ≤ ω * frobNorm D := by
    unfold frobNorm; rw [← Real.sqrt_sq hω, ← Real.sqrt_mul (sq_nonneg ω)]
    exact Real.sqrt_le_sqrt (hop D)
  set Pdiff : Matrix (Fin B) (Fin r) ℝ :=
    (3 : ℝ) • (U * GU - V * GV) - (2 : ℝ) • (U * GU ^ 2 - V * GV ^ 2) - D
  have hdiff : factoredPeirceEulerStep dt γ Ω U - factoredPeirceEulerStep dt γ Ω V =
      D + dt • ((γ / 2) • Pdiff + Ω * D) := by
    unfold factoredPeirceEulerStep factoredPeirceRHS
    dsimp only [Pdiff, D, GU, GV]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_one]
    module
  rw [hdiff]
  have hpoly_diff : frobNorm Pdiff ≤ (1 + 9 * R ^ 2 + 10 * R ^ 4) * frobNorm D := by
    dsimp only [Pdiff]
    have h1 := frobNorm_sub_le ((3 : ℝ) • (U * GU - V * GV) - (2 : ℝ) • (U * GU ^ 2 - V * GV ^ 2)) D
    have h2 := frobNorm_sub_le ((3 : ℝ) • (U * GU - V * GV)) ((2 : ℝ) • (U * GU ^ 2 - V * GV ^ 2))
    rw [frobNorm_smul, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith
  have hrhs_le : frobNorm ((γ / 2) • Pdiff + Ω * D) ≤ (ω + (γ / 2) * (1 + 9 * R ^ 2 + 10 * R ^ 4)) * frobNorm D := by
    have h1 := frobNorm_add_le ((γ / 2) • Pdiff) (Ω * D)
    rw [frobNorm_smul, abs_of_nonneg (by linarith : 0 ≤ γ / 2)] at h1
    linarith [mul_le_mul_of_nonneg_left hpoly_diff (by linarith : 0 ≤ γ / 2)]
  have htop := frobNorm_add_le D (dt • ((γ / 2) • Pdiff + Ω * D))
  rw [frobNorm_smul, abs_of_nonneg hdt] at htop
  linarith [mul_le_mul_of_nonneg_left hrhs_le hdt]

private lemma euler_cauchy_grid_bounds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ → E) (xStar c₁ : E) (r : ℝ → E) (C₂ h : ℝ)
    (hh : 0 < h) (hexp : ∀ s > 0, x s = xStar + s • c₁ + r s ∧ ‖r s‖ ≤ C₂ * s ^ 2) :
    (h / 2) * (‖c₁‖ - (5 / 2 : ℝ) * C₂ * h) ≤ ‖x (h / 2) - x h‖ ∧
    ‖x (h / 4) - x (h / 2)‖ ≤ (h / 4) * (‖c₁‖ + (5 / 4 : ℝ) * C₂ * h) := by
  obtain ⟨hx1, hr1⟩ := hexp h hh; obtain ⟨hx2, hr2⟩ := hexp (h / 2) (by linarith); obtain ⟨hx4, hr4⟩ := hexp (h / 4) (by linarith)
  have hd12 : x (h / 2) - x h = (-(h / 2)) • c₁ + (r (h / 2) - r h) := by rw [hx2, hx1]; module
  have hd24 : x (h / 4) - x (h / 2) = (-(h / 4)) • c₁ + (r (h / 4) - r (h / 2)) := by rw [hx4, hx2]; module
  have hlo : (h / 2) * (‖c₁‖ - (5 / 2 : ℝ) * C₂ * h) ≤ ‖x (h / 2) - x h‖ := by
    have hmain : ‖(-(h / 2)) • c₁‖ = (h / 2) * ‖c₁‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have hr_diff : ‖r (h / 2) - r h‖ ≤ (5 / 4 : ℝ) * C₂ * h ^ 2 := by linarith [norm_sub_le (r (h / 2)) (r h)]
    have hrev : ‖(-(h / 2)) • c₁‖ - ‖r (h / 2) - r h‖ ≤ ‖(-(h / 2)) • c₁ + (r (h / 2) - r h)‖ := by
      have h1 := norm_add_le ((-(h / 2)) • c₁ + (r (h / 2) - r h)) (-(r (h / 2) - r h))
      rw [add_neg_cancel_right, norm_neg] at h1; linarith
    rw [← hd12, hmain] at hrev; nlinarith
  have hhi : ‖x (h / 4) - x (h / 2)‖ ≤ (h / 4) * (‖c₁‖ + (5 / 4 : ℝ) * C₂ * h) := by
    rw [hd24]
    have hmain : ‖(-(h / 4)) • c₁‖ = (h / 4) * ‖c₁‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have hr_diff : ‖r (h / 4) - r (h / 2)‖ ≤ (5 / 16 : ℝ) * C₂ * h ^ 2 := by linarith [norm_sub_le (r (h / 4)) (r (h / 2))]
    nlinarith [norm_add_le ((-(h / 4)) • c₁) (r (h / 4) - r (h / 2))]
  exact ⟨hlo, hhi⟩

/-- **Explicit `D3` `G → 2G → 4G` Euler Cauchy Contraction Certificate (`≤ 0.60`):**
Grid-halving resolution `85 C₂ h ≤ 4 ‖c₁‖` guarantees `‖x(h/4) - x(h/2)‖ ≤ (3/5) ‖x(h/2) - x(h)‖`. -/
theorem euler_cauchy_contraction_060 {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ → E) (xStar c₁ : E) (r : ℝ → E) (C₂ h : ℝ)
    (hh : 0 < h) (_hC2 : 0 ≤ C₂) (_hc1 : 0 < ‖c₁‖)
    (hexp : ∀ s > 0, x s = xStar + s • c₁ + r s ∧ ‖r s‖ ≤ C₂ * s ^ 2)
    (hres : 85 * C₂ * h ≤ 4 * ‖c₁‖) :
    (h / 2) * (‖c₁‖ - (5 / 2 : ℝ) * C₂ * h) ≤ ‖x (h / 2) - x h‖ ∧
    ‖x (h / 4) - x (h / 2)‖ ≤ (h / 4) * (‖c₁‖ + (5 / 4 : ℝ) * C₂ * h) ∧
    ‖x (h / 4) - x (h / 2)‖ ≤ (3 / 5 : ℝ) * ‖x (h / 2) - x h‖ := by
  obtain ⟨hlo, hhi⟩ := euler_cauchy_grid_bounds x xStar c₁ r C₂ h hh hexp
  refine ⟨hlo, hhi, ?_⟩; nlinarith

/-- **Asymptotic `1/2 + ε` Cauchy Tightening (`G → 2G → 4G`):**
For ANY `ε > 0`, `(15 + 20 ε) C₂ h ≤ 8 ε ‖c₁‖` guarantees
`‖x(h/4) - x(h/2)‖ ≤ (1/2 + ε) ‖x(h/2) - x(h)‖` (recovering `85 C₂ h ≤ 4 ‖c₁‖` at `ε = 1/10`). -/
theorem euler_cauchy_contraction_eps {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ → E) (xStar c₁ : E) (r : ℝ → E) (C₂ h ε : ℝ)
    (hh : 0 < h) (_hC2 : 0 ≤ C₂) (_hc1 : 0 < ‖c₁‖) (hε : 0 < ε)
    (hexp : ∀ s > 0, x s = xStar + s • c₁ + r s ∧ ‖r s‖ ≤ C₂ * s ^ 2)
    (hres : (15 + 20 * ε) * C₂ * h ≤ 8 * ε * ‖c₁‖) :
    ‖x (h / 4) - x (h / 2)‖ ≤ (1 / 2 + ε) * ‖x (h / 2) - x h‖ := by
  obtain ⟨hlo, hhi⟩ := euler_cauchy_grid_bounds x xStar c₁ r C₂ h hh hexp
  have hmul : (1 / 2 + ε) * ((h / 2) * (‖c₁‖ - (5 / 2 : ℝ) * C₂ * h)) ≤
      (1 / 2 + ε) * ‖x (h / 2) - x h‖ :=
    mul_le_mul_of_nonneg_left hlo (by linarith)
  have hgap : (h / 4) * (‖c₁‖ + (5 / 4 : ℝ) * C₂ * h) ≤
      (1 / 2 + ε) * ((h / 2) * (‖c₁‖ - (5 / 2 : ℝ) * C₂ * h)) := by
    have hsub : (1 / 2 + ε) * ((h / 2) * (‖c₁‖ - (5 / 2 : ℝ) * C₂ * h)) -
        (h / 4) * (‖c₁‖ + (5 / 4 : ℝ) * C₂ * h) =
        (h / 16) * (8 * ε * ‖c₁‖ - (15 + 20 * ε) * C₂ * h) := by ring
    nlinarith
  exact hhi.trans (hgap.trans hmul)

end DiscreteGronwallAndD3Cauchy

end

end Relic.DiscreteEulerPeirceStiefelTube
