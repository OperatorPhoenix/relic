import Mathlib

/-!
# Noncommutative Hermite Idempotent Purification & Unique Ordered Slope-Interval Factorization

Machine-checked (`0 sorry`, 3 standard axioms `[Classical.choice, Quot.sound, propext]`, `law`
extent, zero NT / ultrafilters) formalization of Paper 8 (`§19 Lem 19.1–19.3`):
1. **Noncommutative Hermite Purification (§1):** `hermitePoly`, `hermitePoly_two`/`three`,
   `hermitePoly_symm_add`, `X_pow_dvd_hermitePoly`, `one_sub_X_pow_dvd_one_sub_hermitePoly`,
   `aeval_idempotent`, `noncomm_hermite_idempotence_defect_purification` (plus explicit `P_2`, `P_3`),
   `noncomm_hermite_bit_identity` (`Lem 19.3` Eq. 19.1), `commute_hermite_perturbation_order_k`,
   and `noncomm_P2_peirce_decomposition`.
2. **Real Scalar Bleed & Lipschitz (§2):** `hermiteReal`, `hasDerivAt_hermiteReal`,
   `hermiteReal_mem_Icc`, `hermiteReal_symm`, `hermiteReal_bleed_bound` (`C(2k-1,k) x^k`),
   `hermiteReal_lipschitzOn` (`3/2` for `P_2`, `15/8` for `P_3`).
3. **Ordered Nilpotent Slope-Interval Factorization (§3):** `MSeries`, `sMul_assoc`, `sMul_sInv`,
   `sInv_sMul`, `sMul_hasSlopeIn`, `sInv_hasSlopeIn`, `ordered_slope_factorization_unique`,
   `ordered_slope_factorization_exists_upTo` (`Lem 19.1`), and `left_cancel`/`right_cancel` (`Lem 19.2`).
-/

namespace Relic.Foundations.HermiteIdempotentPurification

open scoped BigOperators Matrix Polynomial

/-! ## 1. General Hermite Polynomials & Noncommutative Idempotent Purification (Paper 8 Lem 19.3) -/

section NoncommutativeHermite

/-- Order-`k` Hermite / Bernstein-beta polynomial `∑_{u=k}^{2k-1} C(2k-1,u) X^u (1-X)^{2k-1-u}`. -/
noncomputable def hermitePoly (k : ℕ) : ℤ[X] :=
  ∑ u ∈ Finset.Icc k (2 * k - 1),
    Polynomial.C (Nat.choose (2 * k - 1) u : ℤ) * Polynomial.X ^ u * (1 - Polynomial.X) ^ (2 * k - 1 - u)

lemma hermitePoly_two : hermitePoly 2 = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 := by
  unfold hermitePoly
  rw [show 2 * 2 - 1 = 3 by decide, show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide)]
  norm_num [Nat.choose]; ring
lemma hermitePoly_three :
    hermitePoly 3 = 10 * Polynomial.X ^ 3 - 15 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 5 := by
  unfold hermitePoly
  rw [show 2 * 3 - 1 = 5 by decide, show Finset.Icc 3 5 = {3, 4, 5} by decide,
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)), Finset.sum_pair (by decide)]
  norm_num [Nat.choose]; ring

/-- Symmetry identity: `P_k(X) + P_k(1 - X) = 1` in `ℤ[X]` for every `k ≥ 1`. -/
theorem hermitePoly_symm_add {k : ℕ} (hk : 1 ≤ k) :
    hermitePoly k + (hermitePoly k).comp (1 - Polynomial.X) = 1 := by
  have hbinom : (Polynomial.X + (1 - Polynomial.X) : ℤ[X]) ^ (2 * k - 1) =
      ∑ u ∈ Finset.range (2 * k),
        Polynomial.C (Nat.choose (2 * k - 1) u : ℤ) * Polynomial.X ^ u * (1 - Polynomial.X) ^ (2 * k - 1 - u) := by
    rw [add_pow, show 2 * k - 1 + 1 = 2 * k by omega]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc, mul_comm]
  have h1 : (Polynomial.X + (1 - Polynomial.X) : ℤ[X]) ^ (2 * k - 1) = 1 := by
    rw [show Polynomial.X + (1 - Polynomial.X) = (1 : ℤ[X]) by ring, one_pow]
  have hsplit : Finset.range (2 * k) = Finset.range k ∪ Finset.Icc k (2 * k - 1) := by
    ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc k (2 * k - 1)) :=
    Finset.disjoint_left.mpr fun u h1 h2 => by simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hcomp : (hermitePoly k).comp (1 - Polynomial.X) =
      ∑ u ∈ Finset.range k,
        Polynomial.C (Nat.choose (2 * k - 1) u : ℤ) * Polynomial.X ^ u * (1 - Polynomial.X) ^ (2 * k - 1 - u) := by
    unfold hermitePoly; rw [Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp, sub_sub_cancel]
    refine Finset.sum_bij (fun u _ => 2 * k - 1 - u)
      (fun u hu => by simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢; omega)
      (fun u₁ hu₁ u₂ hu₂ h => by simp only [Finset.mem_Icc] at hu₁ hu₂; omega)
      (fun v hv => ⟨2 * k - 1 - v, by simp only [Finset.mem_range, Finset.mem_Icc] at hv ⊢; omega,
        by simp only [Finset.mem_range] at hv; omega⟩)
      (fun u hu => by simp only [Finset.mem_Icc] at hu; rw [Nat.choose_symm hu.2,
        show 2 * k - 1 - (2 * k - 1 - u) = u by omega]; ring)
  rw [hcomp]; unfold hermitePoly; rw [add_comm, ← Finset.sum_union hdisj, ← hsplit, ← hbinom, h1]

theorem X_pow_dvd_hermitePoly (k : ℕ) : Polynomial.X ^ k ∣ hermitePoly k :=
  Finset.dvd_sum fun _ hu =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (Finset.mem_Icc.mp hu).1) _) _
theorem one_sub_X_pow_dvd_one_sub_hermitePoly {k : ℕ} (hk : 1 ≤ k) :
    (1 - Polynomial.X) ^ k ∣ (1 - hermitePoly k) := by
  rw [show 1 - hermitePoly k = (hermitePoly k).comp (1 - Polynomial.X) by
    linear_combination -(hermitePoly_symm_add hk)]
  obtain ⟨q, hq⟩ := X_pow_dvd_hermitePoly k
  exact ⟨q.comp (1 - Polynomial.X), by rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]⟩
lemma hermitePoly_eval_zero {k : ℕ} (hk : 1 ≤ k) : (hermitePoly k).eval 0 = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_hermitePoly k
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), zero_mul]
lemma hermitePoly_eval_one {k : ℕ} (hk : 1 ≤ k) : (hermitePoly k).eval 1 = 1 := by
  simpa [hermitePoly_eval_zero hk] using congrArg (Polynomial.eval 1) (hermitePoly_symm_add hk)
lemma hermitePoly_coeff_eq_zero_of_lt {k i : ℕ} (hi : i < k) : (hermitePoly k).coeff i = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_hermitePoly k
  rw [hq, Polynomial.coeff_X_pow_mul']; exact if_neg (not_le.mpr hi)
lemma hermitePoly_natDegree_le (k : ℕ) : (hermitePoly k).natDegree ≤ 2 * k - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
  have hu_le : u ≤ 2 * k - 1 := (Finset.mem_Icc.mp hu).2
  have h1 : (Polynomial.C (Nat.choose (2 * k - 1) u : ℤ) * Polynomial.X ^ u).natDegree ≤ u :=
    le_trans Polynomial.natDegree_mul_le (by simp)
  have h1x : (1 - Polynomial.X : ℤ[X]).natDegree ≤ 1 := le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have h2 : ((1 - Polynomial.X : ℤ[X]) ^ (2 * k - 1 - u)).natDegree ≤ 2 * k - 1 - u :=
    le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (2 * k - 1 - u) h1x)
  exact le_trans Polynomial.natDegree_mul_le (by omega)
theorem hermitePoly_comp_one_add {k : ℕ} (hk : 1 ≤ k) :
    (hermitePoly k).comp (1 + Polynomial.X) = 1 - (hermitePoly k).comp (-Polynomial.X) := by
  have h := congrArg (fun p => p.comp (-Polynomial.X)) (hermitePoly_symm_add hk)
  simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.comp_assoc,
    Polynomial.sub_comp, Polynomial.X_comp, sub_neg_eq_add] at h; linear_combination h

/-- Universal noncommutative idempotent evaluation: over ANY ring `R`, `M² = M` implies
`aeval M f = f(0) (1 - M) + f(1) M`. -/
theorem aeval_idempotent {R : Type*} [Ring R] (M : R) (hM : M * M = M) (f : ℤ[X]) :
    Polynomial.aeval M f = ((f.eval 0 : ℤ) : R) * (1 - M) + ((f.eval 1 : ℤ) : R) * M := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, Int.cast_add, hp, hq]; noncomm_ring
  | monomial n a =>
      cases n with
      | zero => simp [Polynomial.monomial_zero_left]; noncomm_ring
      | succ m =>
          have hpow : M ^ (m + 1) = M := by
            induction m with | zero => simp | succ r ih => rw [pow_succ, ih, hM]
          simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero m), hpow]

/-- **Universal Noncommutative Idempotence-Defect Purification:** over ANY noncommutative ring `R`,
`(X² - X)^k` divides `P_k(X)² - P_k(X)` via a universal polynomial `Q_k ∈ ℤ[X]`. -/
theorem noncomm_hermite_idempotence_defect_purification {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : ℤ[X], ∀ {R : Type*} [Ring R] (X : R),
      (Polynomial.aeval X (hermitePoly k)) ^ 2 - Polynomial.aeval X (hermitePoly k) =
        (X ^ 2 - X) ^ k * Polynomial.aeval X Q := by
  obtain ⟨q₁, hq₁⟩ := X_pow_dvd_hermitePoly k
  obtain ⟨q₂, hq₂⟩ := one_sub_X_pow_dvd_one_sub_hermitePoly hk
  refine ⟨(-1 : ℤ[X]) ^ (k + 1) * (q₁ * q₂), fun {R} _ X => ?_⟩
  have hprod : hermitePoly k * (1 - hermitePoly k) = (Polynomial.X * (1 - Polynomial.X)) ^ k * (q₁ * q₂) := by
    rw [hq₂]; conv_lhs => rw [hq₁]
    rw [mul_pow]; ring
  have hpoly : (hermitePoly k) ^ 2 - hermitePoly k =
      (Polynomial.X ^ 2 - Polynomial.X) ^ k * ((-1 : ℤ[X]) ^ (k + 1) * (q₁ * q₂)) := by
    calc (hermitePoly k) ^ 2 - hermitePoly k = -(hermitePoly k * (1 - hermitePoly k)) := by ring
      _ = -((-(Polynomial.X ^ 2 - Polynomial.X)) ^ k * (q₁ * q₂)) := by
          rw [hprod, show (Polynomial.X * (1 - Polynomial.X) : ℤ[X]) = -(Polynomial.X ^ 2 - Polynomial.X) by ring]
      _ = (Polynomial.X ^ 2 - Polynomial.X) ^ k * ((-1 : ℤ[X]) ^ (k + 1) * (q₁ * q₂)) := by
          rw [neg_pow, pow_succ]; ring
  simpa only [map_sub, map_pow, map_mul, Polynomial.aeval_X] using congrArg (Polynomial.aeval X) hpoly

theorem noncomm_P2_idempotence_defect {R : Type*} [Ring R] (X : R) :
    (3 * X ^ 2 - 2 * X ^ 3) ^ 2 - (3 * X ^ 2 - 2 * X ^ 3) = (X ^ 2 - X) ^ 2 * (4 * (X ^ 2 - X) - 3) := by
  have hpoly : ((3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 : ℤ[X]) ^ 2 -
      (3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3)) =
      (Polynomial.X ^ 2 - Polynomial.X) ^ 2 * (4 * (Polynomial.X ^ 2 - Polynomial.X) - 3) := by ring
  simpa [map_ofNat] using congrArg (Polynomial.aeval X) hpoly
theorem noncomm_P3_idempotence_defect {R : Type*} [Ring R] (X : R) :
    (10 * X ^ 3 - 15 * X ^ 4 + 6 * X ^ 5) ^ 2 - (10 * X ^ 3 - 15 * X ^ 4 + 6 * X ^ 5) =
      (X ^ 2 - X) ^ 3 * (36 * (X ^ 2 - X) ^ 2 - 15 * (X ^ 2 - X) + 10) := by
  have hpoly : ((10 * Polynomial.X ^ 3 - 15 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 5 : ℤ[X]) ^ 2 -
      (10 * Polynomial.X ^ 3 - 15 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 5)) =
      (Polynomial.X ^ 2 - Polynomial.X) ^ 3 *
        (36 * (Polynomial.X ^ 2 - Polynomial.X) ^ 2 - 15 * (Polynomial.X ^ 2 - Polynomial.X) + 10) := by ring
  simpa [map_ofNat] using congrArg (Polynomial.aeval X) hpoly
/-- Left-ordered perturbed powers `S_n = ∑_{i=0}^n C(n, i) W_i M^{n-i}` (Paper 8 `§19.3`). -/
def perturbedPower {R : Type*} [Ring R] (M : R) (W : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : R) * W i * M ^ (n - i)
lemma coeff_comp_neg_X (P : ℤ[X]) (i : ℕ) : (P.comp (-Polynomial.X)).coeff i = (-1 : ℤ) ^ i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        show (-1 : ℤ[X]) ^ n = Polynomial.C ((-1 : ℤ) ^ n) by simp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h <;> simp [h, mul_comm]
lemma hasseDeriv_eval_zero (i : ℕ) (P : ℤ[X]) : (Polynomial.hasseDeriv i P).eval 0 = P.coeff i := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
lemma hasseDeriv_eval_one (i : ℕ) (P : ℤ[X]) :
    (Polynomial.hasseDeriv i P).eval 1 = (P.comp (1 + Polynomial.X)).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
  | monomial n a =>
      rw [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, one_pow, mul_one,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul, add_comm (1 : ℤ[X]) Polynomial.X,
        Polynomial.coeff_X_add_one_pow, mul_comm]
lemma aeval_hasseDeriv_hermitePoly_idempotent {R : Type*} [Ring R] {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    (M : R) (hM : M * M = M) :
    Polynomial.aeval M (Polynomial.hasseDeriv i (hermitePoly k)) =
      (((hermitePoly k).coeff i : ℤ) : R) - (((1 + (-1 : ℤ) ^ i) * (hermitePoly k).coeff i : ℤ) : R) * M := by
  rw [aeval_idempotent M hM, hasseDeriv_eval_zero, hasseDeriv_eval_one, hermitePoly_comp_one_add hk,
    Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by omega), zero_sub, coeff_comp_neg_X]
  push_cast; noncomm_ring
lemma sum_low_hasseDeriv_hermitePoly_zero {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) (M : R) (hM : M * M = M)
    (W : ℕ → R) : ∑ i ∈ Finset.Icc 1 (k - 1), W i * Polynomial.aeval M (Polynomial.hasseDeriv i (hermitePoly k)) = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [aeval_hasseDeriv_hermitePoly_idempotent hk (Finset.mem_Icc.mp hi).1 M hM,
      hermitePoly_coeff_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hi).2; omega)]; simp

/-- Noncommutative Hasse expansion of `∑_{n=0}^d P_n S_n` for ANY ring `R`. -/
theorem noncomm_hasse_expansion {R : Type*} [Ring R] (M : R) (W : ℕ → R)
    (P : ℤ[X]) {d : ℕ} (hd : P.natDegree ≤ d) :
    ∑ n ∈ Finset.range (d + 1), ((P.coeff n : ℤ) : R) * perturbedPower M W n =
      W 0 * Polynomial.aeval M P +
        ∑ i ∈ Finset.Icc 1 d, W i * Polynomial.aeval M (Polynomial.hasseDeriv i P) := by
  unfold perturbedPower
  have hswap : ∑ n ∈ Finset.range (d + 1),
      ((P.coeff n : ℤ) : R) * ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : R) * W i * M ^ (n - i) =
      ∑ i ∈ Finset.range (d + 1),
        W i * ∑ n ∈ Finset.Icc i d, (((Nat.choose n i : ℤ) * P.coeff n : ℤ) : R) * M ^ (n - i) := by
    calc ∑ n ∈ Finset.range (d + 1),
          ((P.coeff n : ℤ) : R) * ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : R) * W i * M ^ (n - i)
        = ∑ n ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1),
            if i ≤ n then W i * ((((Nat.choose n i : ℤ) * P.coeff n : ℤ) : R) * M ^ (n - i)) else 0 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            rw [Finset.mul_sum, ← Finset.sum_filter,
              show Finset.filter (fun i => i ≤ n) (Finset.range (d + 1)) = Finset.range (n + 1) by
                ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast
            have hc1 : ((P.coeff n : ℤ) : R) * W i = W i * ((P.coeff n : ℤ) : R) := (Int.cast_commute _ _).eq
            have hc2 : (Nat.choose n i : R) * W i = W i * (Nat.choose n i : R) := (Nat.cast_commute _ _).eq
            have hc3 : ((P.coeff n : ℤ) : R) * (Nat.choose n i : R) =
                (Nat.choose n i : R) * ((P.coeff n : ℤ) : R) := (Int.cast_commute _ _).eq
            calc (P.coeff n : R) * ((Nat.choose n i : R) * W i * M ^ (n - i))
                = ((P.coeff n : R) * (Nat.choose n i : R)) * W i * M ^ (n - i) := by noncomm_ring
              _ = (Nat.choose n i : R) * ((P.coeff n : R) * W i) * M ^ (n - i) := by rw [hc3]; noncomm_ring
              _ = ((Nat.choose n i : R) * W i) * (P.coeff n : R) * M ^ (n - i) := by rw [hc1]; noncomm_ring
              _ = W i * ((Nat.choose n i : R) * (P.coeff n : R) * M ^ (n - i)) := by rw [hc2]; noncomm_ring
      _ = ∑ i ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
            if i ≤ n then W i * ((((Nat.choose n i : ℤ) * P.coeff n : ℤ) : R) * M ^ (n - i)) else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (d + 1),
            W i * ∑ n ∈ Finset.Icc i d, (((Nat.choose n i : ℤ) * P.coeff n : ℤ) : R) * M ^ (n - i) :=
            Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_filter, Finset.mul_sum]
              exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega)
                fun _ _ => rfl
  have haeval_hasse : ∀ i ≤ d,
      ∑ n ∈ Finset.Icc i d, (((Nat.choose n i : ℤ) * P.coeff n : ℤ) : R) * M ^ (n - i) =
        Polynomial.aeval M (Polynomial.hasseDeriv i P) := fun i hid => by
    have hdeg : (Polynomial.hasseDeriv i P).natDegree ≤ d - i :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [Polynomial.aeval_eq_sum_range' (n := d - i + 1) (by omega)]
    refine Finset.sum_bij (fun n _ => n - i)
      (fun n hn => by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ h => by simp only [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun j hj => ⟨i + j, by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
      (fun n hn => by rw [Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1,
        Algebra.smul_def, eq_intCast])
  rw [hswap, show Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 d),
    haeval_hasse 0 (Nat.zero_le d), Polynomial.hasseDeriv_zero, LinearMap.id_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [haeval_hasse i (Finset.mem_Icc.mp hi).2])

/-- **Exact Paper 8 `Lemma 19.3` Noncommutative Bit Identity (Eq. 19.1):**
Over ANY ring `R`, for `M² = M`, `k ≥ 1`, and ANY non-commuting `W : ℕ → R` (`W 0 = 1`),
all perturbation operators `W 1, ..., W (k - 1)` vanish identically. -/
theorem noncomm_hermite_bit_identity {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k)
    (M : R) (hM : M * M = M) (W : ℕ → R) (hW0 : W 0 = 1) :
    M = ∑ n ∈ Finset.Icc 1 (2 * k - 1), (((hermitePoly k).coeff n : ℤ) : R) * perturbedPower M W n +
        ∑ i ∈ Finset.Icc k (2 * k - 1),
          W i * (-(((hermitePoly k).coeff i : ℤ) : R) +
            (((1 + (-1 : ℤ) ^ i) * (hermitePoly k).coeff i : ℤ) : R) * M) := by
  have hexp := noncomm_hasse_expansion M W (hermitePoly k) (hermitePoly_natDegree_le k)
  have hP_M : Polynomial.aeval M (hermitePoly k) = M := by
    rw [aeval_idempotent M hM, hermitePoly_eval_zero hk, hermitePoly_eval_one hk]; simp
  rw [hW0, one_mul, hP_M,
    show Finset.range (2 * k - 1 + 1) = insert 0 (Finset.Icc 1 (2 * k - 1)) by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (2 * k - 1)),
    hermitePoly_coeff_eq_zero_of_lt hk, Int.cast_zero, zero_mul, zero_add] at hexp
  have htail : ∑ i ∈ Finset.Icc 1 (2 * k - 1),
      W i * Polynomial.aeval M (Polynomial.hasseDeriv i (hermitePoly k)) =
      -(∑ i ∈ Finset.Icc k (2 * k - 1),
        W i * (-(((hermitePoly k).coeff i : ℤ) : R) +
          (((1 + (-1 : ℤ) ^ i) * (hermitePoly k).coeff i : ℤ) : R) * M)) := by
    rw [show Finset.Icc 1 (2 * k - 1) = Finset.Icc 1 (k - 1) ∪ Finset.Icc k (2 * k - 1) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2; omega),
      sum_low_hasseDeriv_hermitePoly_zero hk M hM W, zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [aeval_hasseDeriv_hermitePoly_idempotent hk (le_trans hk (Finset.mem_Icc.mp hi).1) M hM]; noncomm_ring
  rw [htail, ← sub_eq_add_neg] at hexp
  exact eq_add_of_sub_eq hexp.symm

/-- Explicit `k = 2` Paper 8 `Lem 19.3` identity: `M = 3 S₂ - 2 S₃ + W₂ (6 M - 3) + 2 W₃`. -/
theorem noncomm_P2_bit_identity {R : Type*} [Ring R] (M : R) (hM : M * M = M)
    (W : ℕ → R) (hW0 : W 0 = 1) :
    M = 3 * perturbedPower M W 2 - 2 * perturbedPower M W 3 + W 2 * (6 * M - 3) + W 3 * 2 := by
  have h := noncomm_hermite_bit_identity (k := 2) (by decide) M hM W hW0
  rw [show 2 * 2 - 1 = 3 by decide, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    show Finset.Icc 2 3 = {2, 3} by decide, hermitePoly_two,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h
  have hc1 : ((3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 : ℤ[X]).coeff 1) = 0 := by simp [Polynomial.coeff_X_pow]
  have hc2 : ((3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 : ℤ[X]).coeff 2) = 3 := by simp [Polynomial.coeff_X_pow]
  have hc3 : ((3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 : ℤ[X]).coeff 3) = -2 := by simp [Polynomial.coeff_X_pow]
  rw [hc1, hc2, hc3] at h; norm_num at h; exact h.trans (by noncomm_ring)

/-- **Commuting Perturbation Order-`k` Collapse:** when `Commute M W` and `M² = M`,
`P_k(M + W) - M` is an exact multiple of `W^k`. -/
theorem commute_hermite_perturbation_order_k {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k)
    (M W : R) (hM : M * M = M) (hcomm : Commute M W) :
    Polynomial.aeval (M + W) (hermitePoly k) - M =
      W ^ k * ∑ i ∈ Finset.Icc k (2 * k - 1),
        W ^ (i - k) * Polynomial.aeval M (Polynomial.hasseDeriv i (hermitePoly k)) := by
  have hS : ∀ n : ℕ, perturbedPower M (fun i => W ^ i) n = (M + W) ^ n := fun n => by
    unfold perturbedPower; have hpow := (hcomm.symm).add_pow n; rw [add_comm W M] at hpow; rw [hpow]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(Nat.cast_commute (Nat.choose n i) (W ^ i)).eq, mul_assoc,
        (Nat.cast_commute (Nat.choose n i) (M ^ (n - i))).eq, ← mul_assoc]
  have hexp := noncomm_hasse_expansion M (fun i => W ^ i) (hermitePoly k) (hermitePoly_natDegree_le k)
  have hP_M : Polynomial.aeval M (hermitePoly k) = M := by
    rw [aeval_idempotent M hM, hermitePoly_eval_zero hk, hermitePoly_eval_one hk]; simp
  have hP_MW : ∑ n ∈ Finset.range (2 * k - 1 + 1),
      (((hermitePoly k).coeff n : ℤ) : R) * (M + W) ^ n = Polynomial.aeval (M + W) (hermitePoly k) := by
    rw [Polynomial.aeval_eq_sum_range' (n := 2 * k - 1 + 1) (Nat.lt_succ_of_le (hermitePoly_natDegree_le k))]
    exact Finset.sum_congr rfl fun n _ => by rw [Algebra.smul_def, eq_intCast]
  simp_rw [hS] at hexp
  rw [hP_MW, pow_zero, one_mul, hP_M,
    show Finset.Icc 1 (2 * k - 1) = Finset.Icc 1 (k - 1) ∪ Finset.Icc k (2 * k - 1) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega),
    sum_low_hasseDeriv_hermitePoly_zero hk M hM _, zero_add] at hexp
  rw [sub_eq_iff_eq_add', hexp, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hi).1])

/-- **Noncommutative Peirce Tangent Decomposition for `P_2(M + W) - M`:** isolates exact order-1
tangent shift `M W (1 - M) + (1 - M) W M` and proves Peirce diagonal block vanishes to order `≥ 2`. -/
theorem noncomm_P2_peirce_decomposition {R : Type*} [Ring R] (M W : R) (hM : M * M = M) :
    ((3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M = (M * W * (1 - M) + (1 - M) * W * M) +
        (3 * W ^ 2 - 2 * (M * W ^ 2 + W * M * W + W ^ 2 * M) - 2 * W ^ 3)) ∧
    (M * ((3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M) * M =
      M * (3 * W ^ 2 - 2 * (M * W ^ 2 + W * M * W + W ^ 2 * M) - 2 * W ^ 3) * M) := by
  have hWMM : W * M * M = W * M := by rw [mul_assoc, hM]
  have h1 : (3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M = (M * W * (1 - M) + (1 - M) * W * M) +
      (3 * W ^ 2 - 2 * (M * W ^ 2 + W * M * W + W ^ 2 * M) - 2 * W ^ 3) := by
    calc (3 * (M + W) ^ 2 - 2 * (M + W) ^ 3) - M
        = 3 * (M * M + M * W + W * M + W ^ 2) - 2 * (M * M * M + M * M * W + M * W * M + M * W ^ 2 +
            W * M * M + W * M * W + W ^ 2 * M + W ^ 3) - M := by noncomm_ring
      _ = 3 * (M + M * W + W * M + W ^ 2) - 2 * (M + M * W + M * W * M + M * W ^ 2 +
            W * M + W * M * W + W ^ 2 * M + W ^ 3) - M := by rw [hM, hM, hWMM]
      _ = _ := by noncomm_ring
  refine ⟨h1, ?_⟩; rw [h1, mul_add, add_mul]
  have hM1 : (1 - M) * M = 0 := by rw [sub_mul, one_mul, hM, sub_self]
  have h1M : M * (1 - M) = 0 := by rw [mul_sub, mul_one, hM, sub_self]
  have hoff : M * (M * W * (1 - M) + (1 - M) * W * M) * M = 0 := by
    calc M * (M * W * (1 - M) + (1 - M) * W * M) * M
        = M * (M * W) * ((1 - M) * M) + (M * (1 - M)) * (W * M * M) := by noncomm_ring
      _ = 0 := by rw [hM1, h1M]; simp
  rw [hoff, zero_add]

end NoncommutativeHermite

/-! ## 2. Scalar Real `[0, 1]`-Invariance, Derivative, Lipschitz `3/2`/`15/8` & `O(ε^k)` Bleed -/

section ScalarRealHermite

noncomputable def hermiteReal (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (hermitePoly k)
lemma hermiteReal_eq_sum (k : ℕ) (x : ℝ) :
    hermiteReal k x = ∑ u ∈ Finset.Icc k (2 * k - 1),
      (Nat.choose (2 * k - 1) u : ℝ) * x ^ u * (1 - x) ^ (2 * k - 1 - u) := by
  unfold hermiteReal hermitePoly; simp [map_sum, map_mul, map_pow, map_sub]
lemma hermiteReal_two (x : ℝ) : hermiteReal 2 x = 3 * x ^ 2 - 2 * x ^ 3 := by
  unfold hermiteReal; rw [hermitePoly_two]; simp [map_ofNat]
lemma hermiteReal_three (x : ℝ) : hermiteReal 3 x = 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 := by
  unfold hermiteReal; rw [hermitePoly_three]; simp [map_ofNat]
lemma aeval_intCast_eq (P : ℤ[X]) (z : ℤ) : Polynomial.aeval (z : ℝ) P = ((P.eval z : ℤ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
lemma hermiteReal_zero {k : ℕ} (hk : 1 ≤ k) : hermiteReal k 0 = 0 := by
  unfold hermiteReal; simpa [hermitePoly_eval_zero hk] using aeval_intCast_eq (hermitePoly k) 0
lemma hermiteReal_one {k : ℕ} (hk : 1 ≤ k) : hermiteReal k 1 = 1 := by
  unfold hermiteReal; simpa [hermitePoly_eval_one hk] using aeval_intCast_eq (hermitePoly k) 1
theorem hermiteReal_symm {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : hermiteReal k (1 - x) = 1 - hermiteReal k x := by
  have h := congrArg (Polynomial.aeval x) (hermitePoly_symm_add hk)
  simp only [map_add, Polynomial.aeval_comp, map_sub, map_one, Polynomial.aeval_X] at h; unfold hermiteReal; linarith
theorem hermiteReal_mem_Icc {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    hermiteReal k x ∈ Set.Icc (0 : ℝ) 1 := by
  have hnn : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ hermiteReal k y := fun y hy0 hy1 => by
    rw [hermiteReal_eq_sum]; exact Finset.sum_nonneg fun _ _ => by positivity
  have h1 := hnn (1 - x) (by linarith) (by linarith); rw [hermiteReal_symm hk] at h1; exact ⟨hnn x hx0 hx1, by linarith⟩

/-- **Exact Derivative of `P_k`:** `P_k'(x) = k C(2k-1, k) x^{k-1} (1 - x)^{k-1}`. -/
theorem hasDerivAt_hermiteReal {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (hermiteReal k)
      ((k * Nat.choose (2 * k - 1) k : ℝ) * x ^ (k - 1) * (1 - x) ^ (k - 1)) x := by
  rw [show hermiteReal k = fun t => ∑ u ∈ Finset.Icc k (2 * k - 1),
      (Nat.choose (2 * k - 1) u : ℝ) * t ^ u * (1 - t) ^ (2 * k - 1 - u) from
    funext (hermiteReal_eq_sum k)]
  let f : ℕ → ℝ := fun u => (u * Nat.choose (2 * k - 1) u : ℝ) * x ^ (u - 1) * (1 - x) ^ (2 * k - 1 - u)
  have hterm : ∀ u ∈ Finset.Icc k (2 * k - 1),
      HasDerivAt (fun t : ℝ => (Nat.choose (2 * k - 1) u : ℝ) * t ^ u * (1 - t) ^ (2 * k - 1 - u))
        (f u - f (u + 1)) x := fun u hu => by
    have hu_le : u ≤ 2 * k - 1 := (Finset.mem_Icc.mp hu).2
    have h1 := (hasDerivAt_pow u x).const_mul (Nat.choose (2 * k - 1) u : ℝ)
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (2 * k - 1 - u))
        (((2 * k - 1 - u : ℕ) : ℝ) * (1 - x) ^ (2 * k - 1 - u - 1) * (-1)) x :=
      (hasDerivAt_pow (2 * k - 1 - u) (1 - x)).comp x hsub
    refine (h1.mul h2).congr_deriv ?_; dsimp only [f]
    by_cases htop : u = 2 * k - 1
    · subst htop; rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]; simp
    · have hbin : (u + 1) * Nat.choose (2 * k - 1) (u + 1) =
          (2 * k - 1 - u) * Nat.choose (2 * k - 1) u := by linarith [Nat.choose_succ_right_eq (2 * k - 1) u]
      have hbinR : ((u + 1 : ℕ) : ℝ) * (Nat.choose (2 * k - 1) (u + 1) : ℝ) =
          ((2 * k - 1 - u : ℕ) : ℝ) * (Nat.choose (2 * k - 1) u : ℝ) := by exact_mod_cast hbin
      rw [show u + 1 - 1 = u by omega, show 2 * k - 1 - (u + 1) = 2 * k - 1 - u - 1 by omega]
      push_cast at hbinR ⊢
      linear_combination (x ^ u * (1 - x) ^ (2 * k - 1 - u - 1)) * hbinR
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have htel : ∀ a b : ℕ, a ≤ b → ∑ u ∈ Finset.Icc a b, (f u - f (u + 1)) = f a - f (b + 1) := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        rw [show Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) by
            ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; ring
  rw [htel k (2 * k - 1) (by omega)]
  have htop0 : f (2 * k - 1 + 1) = 0 := by dsimp only [f]; rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]; simp
  rw [htop0, sub_zero]; dsimp only [f]; rw [show 2 * k - 1 - k = k - 1 by omega]

/-- **Sharp `O(ε^k)` Sub-Threshold Bleed Collapse:** `0 ≤ P_k(x) ≤ C(2k - 1, k) * x^k` on `[0, 1]`. -/
theorem hermiteReal_bleed_bound {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ hermiteReal k x ∧ hermiteReal k x ≤ (Nat.choose (2 * k - 1) k : ℝ) * x ^ k := by
  refine ⟨(hermiteReal_mem_Icc hk hx0 hx1).1, ?_⟩
  let g : ℝ → ℝ := fun t => (Nat.choose (2 * k - 1) k : ℝ) * t ^ k - hermiteReal k t
  have hg_d : ∀ t : ℝ, HasDerivAt g ((k * Nat.choose (2 * k - 1) k : ℝ) * t ^ (k - 1) * (1 - (1 - t) ^ (k - 1))) t :=
    fun t => (((hasDerivAt_pow k t).const_mul (Nat.choose (2 * k - 1) k : ℝ)).sub (hasDerivAt_hermiteReal hk t)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ => (hg_d t).continuousAt.continuousWithinAt) (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt)
    fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht; rw [(hg_d t).deriv]
      have h1mt : (1 - t) ^ (k - 1) ≤ 1 := pow_le_one₀ (by linarith [ht'.2]) (by linarith [ht'.1])
      have ht0 : 0 ≤ t := ht'.1; exact mul_nonneg (by positivity) (by linarith)
  have h0 : g 0 = 0 := by dsimp only [g]; rw [zero_pow (by omega), mul_zero, hermiteReal_zero hk, sub_self]
  have hge := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0; rw [h0] at hge; dsimp only [g] at hge; linarith
/-- **Exact Lipschitz Constant on `[0, 1]`:** `(k * C(2k-1, k)) / 4^{k-1}` (`3/2` for `P_2`, `15/8` for `P_3`). -/
theorem hermiteReal_lipschitzOn {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |hermiteReal k x - hermiteReal k y| ≤ ((k * Nat.choose (2 * k - 1) k : ℝ) / 4 ^ (k - 1)) * |x - y| := by
  set L : ℝ := (k * Nat.choose (2 * k - 1) k : ℝ) / 4 ^ (k - 1)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hlip : LipschitzOnWith (Real.toNNReal L) (hermiteReal k) (Set.Icc 0 1) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun t _ => (hasDerivAt_hermiteReal hk t).differentiableAt) (fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal L hL_nn, (hasDerivAt_hermiteReal hk t).deriv, Real.norm_eq_abs]
      have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have hpow_le : t ^ (k - 1) * (1 - t) ^ (k - 1) ≤ (1 / 4 : ℝ) ^ (k - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg ht0 ht1) (by nlinarith [sq_nonneg (t - 1 / 2)]) (k - 1)
      rw [abs_of_nonneg (by positivity)]
      calc (k * Nat.choose (2 * k - 1) k : ℝ) * t ^ (k - 1) * (1 - t) ^ (k - 1)
          = (k * Nat.choose (2 * k - 1) k : ℝ) * (t ^ (k - 1) * (1 - t) ^ (k - 1)) := by ring
        _ ≤ (k * Nat.choose (2 * k - 1) k : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = L := by dsimp only [L]; rw [one_div_pow]; ring) (convex_Icc 0 1)
  simpa [Real.dist_eq, Real.coe_toNNReal L hL_nn] using hlip.dist_le_mul x hx y hy
theorem hermiteReal_two_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |hermiteReal 2 x - hermiteReal 2 y| ≤ (3 / 2 : ℝ) * |x - y| := by
  have h := hermiteReal_lipschitzOn (k := 2) (by decide) hx hy; norm_num [Nat.choose] at h; exact h
theorem hermiteReal_three_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |hermiteReal 3 x - hermiteReal 3 y| ≤ (15 / 8 : ℝ) * |x - y| := by
  have h := hermiteReal_lipschitzOn (k := 3) (by decide) hx hy; norm_num [Nat.choose] at h; exact h

end ScalarRealHermite

/-! ## 3. Unique Ordered Nilpotent / Block Slope-Interval Factorization (Paper 8 Lem 19.1–19.2) -/

section OrderedSlopeFactorization

/-- Formal matrix series `∑_{d=0}^∞ a_d λ^d` over cell index `C`. -/
abbrev MSeries (C R : Type*) := ℕ → Matrix C C R

def sOne {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] : MSeries C R := fun d => if d = 0 then 1 else 0
def sMul {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (a b : MSeries C R) : MSeries C R :=
  fun d => ∑ p ∈ Finset.range (d + 1), a p * b (d - p)
def IsUnitSeries {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (a : MSeries C R) : Prop := a 0 = 1
def sInv {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (a : MSeries C R) : MSeries C R
  | 0 => 1
  | d + 1 => -(∑ p ∈ Finset.range (d + 1), a (p + 1) * sInv a (d - p))

lemma sOne_sMul {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (a : MSeries C R) : sMul sOne a = a := by
  funext d; unfold sMul; rw [Finset.sum_eq_single 0]
  · simp [sOne]
  · intro _ _ hp; simp [sOne, hp]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
lemma sMul_sOne {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (a : MSeries C R) : sMul a sOne = a := by
  funext d; unfold sMul; rw [Finset.sum_eq_single d]
  · simp [sOne]
  · intro p hp hne; simp [sOne, show d - p ≠ 0 by have := Finset.mem_range.mp hp; omega]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
lemma sMul_assoc {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (a b c : MSeries C R) :
    sMul (sMul a b) c = sMul a (sMul b c) := by
  funext d; unfold sMul
  have hlhs : ∑ s ∈ Finset.range (d + 1), (∑ p ∈ Finset.range (s + 1), a p * b (s - p)) * c (d - s) =
      ∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1 - p), a p * b q * c (d - p - q) := by
    have h1 : ∀ s ∈ Finset.range (d + 1), (∑ p ∈ Finset.range (s + 1), a p * b (s - p)) * c (d - s) =
        ∑ p ∈ Finset.range (d + 1), if p ≤ s then a p * b (s - p) * c (d - s) else 0 := fun s hs => by
      have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); rw [Finset.sum_mul, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext p; simp only [Finset.mem_range, Finset.mem_filter]; omega) fun _ _ => rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ => s - p)
      (fun s hs => by simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega)
      (fun s₁ hs₁ s₂ hs₂ h => by simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂; omega)
      (fun q hq => ⟨p + q, by simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; omega, by omega⟩)
      (fun s hs => by simp only [Finset.mem_filter, Finset.mem_range] at hs; rw [show d - p - (s - p) = d - s by omega])
  have hrhs : ∑ p ∈ Finset.range (d + 1), a p * ∑ q ∈ Finset.range (d - p + 1), b q * c (d - p - q) =
      ∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1 - p), a p * b q * c (d - p - q) :=
    Finset.sum_congr rfl fun p hp => by
      have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [Finset.mul_sum, show d - p + 1 = d + 1 - p by omega]
      exact Finset.sum_congr rfl fun _ _ => (Matrix.mul_assoc _ _ _).symm
  rw [hlhs, hrhs]
lemma sOne_isUnit {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] : IsUnitSeries (sOne (C := C) (R := R)) := by
  simp [IsUnitSeries, sOne]
lemma sMul_isUnit {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] {a b : MSeries C R}
    (ha : IsUnitSeries a) (hb : IsUnitSeries b) : IsUnitSeries (sMul a b) := by unfold IsUnitSeries sMul at *; simp [ha, hb]
lemma sInv_isUnit {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (a : MSeries C R) :
    IsUnitSeries (sInv a) := by simp [IsUnitSeries, sInv]
lemma sMul_sInv {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] {a : MSeries C R} (ha : IsUnitSeries a) :
    sMul a (sInv a) = sOne := by
  funext d; cases d with
  | zero => simp [sMul, sOne, sInv]; exact ha
  | succ m =>
      unfold sMul sOne; simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_range_succ', Nat.sub_zero, ha, Matrix.one_mul, sInv]
      rw [Finset.sum_congr rfl fun _ _ => by rw [Nat.succ_sub_succ], add_neg_cancel]
lemma sInv_sMul {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] {a : MSeries C R} (ha : IsUnitSeries a) :
    sMul (sInv a) a = sOne := by
  have hab := sMul_sInv ha; have hbc := sMul_sInv (sInv_isUnit a)
  have hac : a = sInv (sInv a) := by
    calc a = sMul a sOne := (sMul_sOne a).symm
      _ = sMul a (sMul (sInv a) (sInv (sInv a))) := by rw [hbc]
      _ = sMul (sMul a (sInv a)) (sInv (sInv a)) := (sMul_assoc _ _ _).symm
      _ = sInv (sInv a) := by rw [hab, sOne_sMul]
  conv_lhs => rw [show sMul (sInv a) a = sMul (sInv a) (sInv (sInv a)) from congrArg (sMul (sInv a)) hac]
  exact hbc

/-- Slope-interval support: every nonzero degree-`d` block `(i, j)` has `(t i - t j) / d ∈ I`. -/
def HasSlopeIn {C R : Type*} [Ring R] (t : C → ℝ) (I : Set ℝ) (a : MSeries C R) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ i j : C, a d i j ≠ 0 → (t i - t j) / (d : ℝ) ∈ I
lemma sOne_hasSlopeIn {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (t : C → ℝ) (I : Set ℝ) :
    HasSlopeIn t I (sOne (C := C) (R := R)) := fun _ hd _ _ hne => absurd (by simp [sOne, Nat.ne_of_gt hd]) hne
lemma slope_weighted_avg_mem {I : Set ℝ} (hI : I.OrdConnected) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ti tj tk : ℝ} (h1 : (ti - tj) / (p : ℝ) ∈ I) (h2 : (tj - tk) / (q : ℝ) ∈ I) :
    (ti - tk) / ((p + q : ℕ) : ℝ) ∈ I := by
  set s₁ := (ti - tj) / (p : ℝ); set s₂ := (tj - tk) / (q : ℝ); set s := (ti - tk) / ((p + q : ℕ) : ℝ)
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp; have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpqR : (0 : ℝ) < (p + q : ℕ) := by positivity
  have havg : s = ((p : ℝ) * s₁ + (q : ℝ) * s₂) / ((p + q : ℕ) : ℝ) := by
    dsimp only [s, s₁, s₂]; rw [Nat.cast_add]; field_simp [ne_of_gt hpR, ne_of_gt hqR, ne_of_gt (by linarith : (0 : ℝ) < p + q)]; ring
  by_cases hle : s₁ ≤ s₂
  · exact hI.out h1 h2 ⟨by rw [havg, le_div_iff₀ hpqR, Nat.cast_add]; nlinarith, by rw [havg, div_le_iff₀ hpqR, Nat.cast_add]; nlinarith⟩
  · push Not at hle; exact hI.out h2 h1 ⟨by rw [havg, le_div_iff₀ hpqR, Nat.cast_add]; nlinarith, by rw [havg, div_le_iff₀ hpqR, Nat.cast_add]; nlinarith⟩
/-- **Slope-Interval Subgroup Closure (Multiplication, Paper 8 `Lem 19.1`):** -/
theorem sMul_hasSlopeIn {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (t : C → ℝ) {I : Set ℝ} (hI : I.OrdConnected)
    {a b : MSeries C R} (ha0 : IsUnitSeries a) (hb0 : IsUnitSeries b) (ha : HasSlopeIn t I a) (hb : HasSlopeIn t I b) :
    HasSlopeIn t I (sMul a b) := by
  intro d hd i k hne; unfold sMul at hne; rw [Matrix.sum_apply] at hne
  obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); rw [Matrix.mul_apply] at hp_ne
  obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
  have ha_ne : a p i j ≠ 0 := left_ne_zero_of_mul hj_ne; have hb_ne : b (d - p) j k ≠ 0 := right_ne_zero_of_mul hj_ne
  by_cases hp0 : p = 0
  · subst hp0; have hij : i = j := by by_contra h; apply ha_ne; rw [ha0, Matrix.one_apply, if_neg h]
    subst hij; simpa using hb d hd i k hb_ne
  · by_cases hpeq : p = d
    · subst hpeq; have hjk : j = k := by by_contra h; apply hb_ne; rw [Nat.sub_self, hb0, Matrix.one_apply, if_neg h]
      subst hjk; exact ha p hd i j ha_ne
    · simpa [Nat.add_sub_cancel' hpd] using slope_weighted_avg_mem hI (by omega) (by omega) (ha p (by omega) i j ha_ne) (hb (d - p) (by omega) j k hb_ne)
/-- **Slope-Interval Subgroup Closure (Inversion, Paper 8 `Lem 19.1`):** -/
theorem sInv_hasSlopeIn {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] (t : C → ℝ) {I : Set ℝ} (hI : I.OrdConnected)
    {a : MSeries C R} (ha : HasSlopeIn t I a) : HasSlopeIn t I (sInv a) := by
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd i k hne; cases d with
    | zero => exact absurd hd (Nat.lt_irrefl 0)
    | succ m =>
      rw [sInv, Matrix.neg_apply, neg_ne_zero, Matrix.sum_apply] at hne
      obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); rw [Matrix.mul_apply] at hp_ne
      obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
      have h1 := ha (p + 1) (Nat.succ_pos p) i j (left_ne_zero_of_mul hj_ne); have hb_ne : sInv a (m - p) j k ≠ 0 := right_ne_zero_of_mul hj_ne
      by_cases hq0 : m - p = 0
      · have hjk : j = k := by by_contra h; apply hb_ne; rw [hq0, sInv, Matrix.one_apply, if_neg h]
        subst hjk; simpa [show p + 1 = m + 1 by omega] using h1
      · simpa [show (p + 1) + (m - p) = m + 1 by omega] using slope_weighted_avg_mem hI (Nat.succ_pos p) (by omega) h1 (ih (m - p) (by omega) (by omega) j k hb_ne)

def sListProd {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] : {m : ℕ} → (Fin m → MSeries C R) → MSeries C R
  | 0, _ => sOne
  | _ + 1, F => sMul (F 0) (sListProd (fun r => F r.succ))
lemma sListProd_isUnit {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] :
    ∀ {m : ℕ} (F : Fin m → MSeries C R), (∀ r, IsUnitSeries (F r)) → IsUnitSeries (sListProd F)
  | 0, _, _ => sOne_isUnit
  | _ + 1, _, hF => sMul_isUnit (hF 0) (sListProd_isUnit _ fun r => hF r.succ)
lemma sMul_degree_split {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] {a b : MSeries C R}
    (ha : IsUnitSeries a) (hb : IsUnitSeries b) {d : ℕ} (hd : 0 < d) :
    sMul a b d = a d + b d + ∑ p ∈ Finset.Icc 1 (d - 1), a p * b (d - p) := by
  unfold sMul
  rw [show Finset.range (d + 1) = insert 0 (insert d (Finset.Icc 1 (d - 1))) by
      ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Nat.sub_zero, Nat.sub_self, ha, hb, Matrix.one_mul, Matrix.mul_one]; abel
lemma sListProd_congr_le {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] :
    ∀ {m : ℕ} (A B : Fin m → MSeries C R) (d : ℕ), (∀ r, ∀ e ≤ d, A r e = B r e) → sListProd A d = sListProd B d
  | 0, _, _, _, _ => rfl
  | _ + 1, A, B, d, hAB => by
      simp only [sListProd, sMul]; refine Finset.sum_congr rfl fun p hp => ?_
      have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [hAB 0 p hpd, sListProd_congr_le (fun r => A r.succ) (fun r => B r.succ) (d - p)
        (fun r e he => hAB r.succ e (by omega))]
lemma sListProd_sub_of_agree_lt {C R : Type*} [Ring R] [Fintype C] [DecidableEq C] :
    ∀ {m : ℕ} (F G : Fin m → MSeries C R) (_hF : ∀ r, IsUnitSeries (F r)) (_hG : ∀ r, IsUnitSeries (G r))
      (d : ℕ) (_hd : 0 < d) (_hagree : ∀ r : Fin m, ∀ e < d, F r e = G r e),
      sListProd F d - sListProd G d = ∑ r : Fin m, (F r d - G r d)
  | 0, _, _, _, _, d, hd, _ => by simp [sListProd, sOne, Nat.ne_of_gt hd]
  | m + 1, F, G, hF, hG, d, hd, hagree => by
      simp only [sListProd]
      rw [sMul_degree_split (hF 0) (sListProd_isUnit _ fun r => hF r.succ) hd,
        sMul_degree_split (hG 0) (sListProd_isUnit _ fun r => hG r.succ) hd]
      have hrem : ∑ p ∈ Finset.Icc 1 (d - 1), F 0 p * sListProd (fun r : Fin m => F r.succ) (d - p) =
          ∑ p ∈ Finset.Icc 1 (d - 1), G 0 p * sListProd (fun r : Fin m => G r.succ) (d - p) :=
        Finset.sum_congr rfl fun p hp => by
          have hp1 := (Finset.mem_Icc.mp hp).1; have hpd := (Finset.mem_Icc.mp hp).2
          rw [hagree 0 p (by omega), sListProd_congr_le (fun r => F r.succ) (fun r => G r.succ) (d - p)
            (fun r e he => hagree r.succ e (by omega))]
      have ih := sListProd_sub_of_agree_lt (fun r : Fin m => F r.succ) (fun r : Fin m => G r.succ)
        (fun r => hF r.succ) (fun r => hG r.succ) d hd (fun r e he => hagree r.succ e he)
      rw [Fin.sum_univ_succ, hrem, ← ih]; abel

/-- **Uniqueness of Ordered Slope-Interval Factorization (`Paper 8 Lem 19.1`):** -/
theorem ordered_slope_factorization_unique {C R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    {m : ℕ} (t : C → ℝ) (I : Fin m → Set ℝ)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (I r₁) (I r₂))
    (F G : Fin m → MSeries C R) (hF0 : ∀ r, IsUnitSeries (F r)) (hG0 : ∀ r, IsUnitSeries (G r))
    (hFI : ∀ r, HasSlopeIn t (I r) (F r)) (hGI : ∀ r, HasSlopeIn t (I r) (G r))
    (heq : sListProd F = sListProd G) : F = G := by
  have hdeg : ∀ d : ℕ, ∀ r : Fin m, F r d = G r d := fun d => by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      cases d with
      | zero => intro r; exact (hF0 r).trans (hG0 r).symm
      | succ k =>
        have hsub := sListProd_sub_of_agree_lt F G hF0 hG0 (k + 1) (Nat.succ_pos k) (fun r e he => ih e he r)
        rw [heq, sub_self] at hsub; intro r; ext i j; by_contra hne
        have hmem : (t i - t j) / ((k + 1 : ℕ) : ℝ) ∈ I r := by
          by_cases hFne : F r (k + 1) i j ≠ 0
          · exact hFI r (k + 1) (Nat.succ_pos k) i j hFne
          · push Not at hFne; exact hGI r (k + 1) (Nat.succ_pos k) i j (fun h => hne (hFne.trans h.symm))
        have hsum0 : (∑ r' : Fin m, (F r' (k + 1) - G r' (k + 1))) i j = 0 := by rw [← hsub]; rfl
        rw [Matrix.sum_apply, Finset.sum_eq_single r] at hsum0
        · exact sub_ne_zero.mpr hne hsum0
        · intro r' _ hr'
          have hF0' : F r' (k + 1) i j = 0 := by
            by_contra h; exact Set.disjoint_left.mp (hdisj r r' hr'.symm) hmem (hFI r' (k + 1) (Nat.succ_pos k) i j h)
          have hG0' : G r' (k + 1) i j = 0 := by
            by_contra h; exact Set.disjoint_left.mp (hdisj r r' hr'.symm) hmem (hGI r' (k + 1) (Nat.succ_pos k) i j h)
          simp [hF0', hG0']
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
  funext r d; exact hdeg d r

/-- **Existence of Ordered Slope-Interval Factorization to Arbitrary Depth `N` (`Paper 8 Lem 19.1`):** -/
theorem ordered_slope_factorization_exists_upTo {C R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    {m : ℕ} (t : C → ℝ) (I : Fin m → Set ℝ) (hcover : ∀ s : ℝ, ∃ r : Fin m, s ∈ I r)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (I r₁) (I r₂))
    (E : MSeries C R) (hE0 : IsUnitSeries E) (N : ℕ) :
    ∃ F : Fin m → MSeries C R, (∀ r, IsUnitSeries (F r)) ∧ (∀ r, HasSlopeIn t (I r) (F r)) ∧
      (∀ d ≤ N, sListProd F d = E d) := by
  classical
  induction N with
  | zero =>
    refine ⟨fun _ => sOne, fun _ => sOne_isUnit, fun _ => sOne_hasSlopeIn t _, fun d hd0 => ?_⟩
    rw [Nat.eq_zero_of_le_zero hd0]; exact (sListProd_isUnit (fun _ => sOne) (fun _ => sOne_isUnit)).trans hE0.symm
  | succ k ih =>
    obtain ⟨F, hF0, hFI, hFk⟩ := ih
    let rem : Matrix C C R := E (k + 1) - sListProd F (k + 1)
    let F' : Fin m → MSeries C R := fun r d => if d = k + 1 then
      F r (k + 1) + Matrix.of fun i j => if (t i - t j) / ((k + 1 : ℕ) : ℝ) ∈ I r then rem i j else 0 else F r d
    have hF'0 : ∀ r, IsUnitSeries (F' r) := fun r => by simpa [IsUnitSeries, F'] using hF0 r
    have hF'I : ∀ r, HasSlopeIn t (I r) (F' r) := fun r d hd i j hne => by
      dsimp only [F'] at hne; split_ifs at hne with hdd
      · subst hdd; rw [Matrix.add_apply, Matrix.of_apply] at hne; by_contra hnot
        have h1 : F r (k + 1) i j = 0 := by by_contra h; exact hnot (hFI r (k + 1) (Nat.succ_pos k) i j h)
        rw [h1, if_neg hnot, add_zero] at hne; exact hne rfl
      · exact hFI r d hd i j hne
    have hlt : ∀ r : Fin m, ∀ e < k + 1, F' r e = F r e := fun r e he => by simp [F', Nat.ne_of_lt he]
    refine ⟨F', hF'0, hF'I, fun d hd => ?_⟩
    by_cases hle : d ≤ k
    · rw [sListProd_congr_le F' F d fun r e he => hlt r e (by omega)]; exact hFk d hle
    · have hdd : d = k + 1 := by omega
      subst hdd
      have hsub := sListProd_sub_of_agree_lt F' F hF'0 hF0 (k + 1) (Nat.succ_pos k) hlt
      have hsum : ∑ r : Fin m, (F' r (k + 1) - F r (k + 1)) = rem := by
        ext i j; rw [Matrix.sum_apply]
        obtain ⟨r₀, hr₀⟩ := hcover ((t i - t j) / ((k + 1 : ℕ) : ℝ))
        rw [Finset.sum_eq_single r₀]
        · simp only [F', ↓reduceIte, Matrix.sub_apply, Matrix.add_apply, add_sub_cancel_left, Matrix.of_apply, hr₀]
        · intro r _ hrne
          have hnot : (t i - t j) / ((k + 1 : ℕ) : ℝ) ∉ I r := fun hr => Set.disjoint_left.mp (hdisj r₀ r hrne.symm) hr₀ hr
          simp only [F', ↓reduceIte, Matrix.sub_apply, Matrix.add_apply, add_sub_cancel_left, Matrix.of_apply, hnot]
        · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
      rw [hsum] at hsub; dsimp only [rem] at hsub; exact (sub_eq_iff_eq_add.mp hsub).trans (sub_add_cancel _ _)

/-- **One-Side Out-of-Interval Cancellation (`Paper 8 Lem 19.2`, Left Upper-Slope Factor):** -/
theorem ordered_slope_factorization_left_cancel {C R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (t : C → ℝ) {I_top I_mid I_bot : Set ℝ} (hI_top : I_top.OrdConnected)
    (h12 : Disjoint I_top I_mid) (h13 : Disjoint I_top I_bot) (h23 : Disjoint I_mid I_bot)
    {L F_top F_mid F_bot G_top G_mid G_bot : MSeries C R}
    (hL0 : IsUnitSeries L) (hFt0 : IsUnitSeries F_top) (hFm0 : IsUnitSeries F_mid) (hFb0 : IsUnitSeries F_bot)
    (hGt0 : IsUnitSeries G_top) (hGm0 : IsUnitSeries G_mid) (hGb0 : IsUnitSeries G_bot)
    (hLI : HasSlopeIn t I_top L) (hFtI : HasSlopeIn t I_top F_top) (hFmI : HasSlopeIn t I_mid F_mid)
    (hFbI : HasSlopeIn t I_bot F_bot) (hGtI : HasSlopeIn t I_top G_top) (hGmI : HasSlopeIn t I_mid G_mid)
    (hGbI : HasSlopeIn t I_bot G_bot)
    (heq : sMul L (sMul F_top (sMul F_mid F_bot)) = sMul G_top (sMul G_mid G_bot)) :
    G_top = sMul L F_top ∧ G_mid = F_mid ∧ G_bot = F_bot ∧ sInv G_mid = sInv F_mid := by
  let I : Fin 3 → Set ℝ := ![I_top, I_mid, I_bot]
  let F' : Fin 3 → MSeries C R := ![sMul L F_top, F_mid, F_bot]; let G' : Fin 3 → MSeries C R := ![G_top, G_mid, G_bot]
  have hu := ordered_slope_factorization_unique t I
    (fun r₁ r₂ _ => by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [I, Disjoint.symm]) F' G'
    (fun r => by fin_cases r; exacts [sMul_isUnit hL0 hFt0, hFm0, hFb0]) (fun r => by fin_cases r <;> assumption)
    (fun r => by fin_cases r; exacts [sMul_hasSlopeIn t hI_top hL0 hFt0 hLI hFtI, hFmI, hFbI])
    (fun r => by fin_cases r <;> assumption)
    (by simp only [sListProd, F', G', Matrix.cons_val_zero, Matrix.cons_val_succ, sMul_sOne]; rw [sMul_assoc, heq])
  exact ⟨(congrFun hu 0).symm, (congrFun hu 1).symm, (congrFun hu 2).symm, congrArg sInv (congrFun hu 1).symm⟩
/-- **One-Side Out-of-Interval Cancellation (`Paper 8 Lem 19.2`, Right Lower-Slope Factor):** -/
theorem ordered_slope_factorization_right_cancel {C R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (t : C → ℝ) {I_top I_mid I_bot : Set ℝ} (hI_bot : I_bot.OrdConnected)
    (h12 : Disjoint I_top I_mid) (h13 : Disjoint I_top I_bot) (h23 : Disjoint I_mid I_bot)
    {B F_top F_mid F_bot G_top G_mid G_bot : MSeries C R}
    (hB0 : IsUnitSeries B) (hFt0 : IsUnitSeries F_top) (hFm0 : IsUnitSeries F_mid) (hFb0 : IsUnitSeries F_bot)
    (hGt0 : IsUnitSeries G_top) (hGm0 : IsUnitSeries G_mid) (hGb0 : IsUnitSeries G_bot)
    (hBI : HasSlopeIn t I_bot B) (hFtI : HasSlopeIn t I_top F_top) (hFmI : HasSlopeIn t I_mid F_mid)
    (hFbI : HasSlopeIn t I_bot F_bot) (hGtI : HasSlopeIn t I_top G_top) (hGmI : HasSlopeIn t I_mid G_mid)
    (hGbI : HasSlopeIn t I_bot G_bot)
    (heq : sMul (sMul F_top (sMul F_mid F_bot)) B = sMul G_top (sMul G_mid G_bot)) :
    G_top = F_top ∧ G_mid = F_mid ∧ G_bot = sMul F_bot B ∧ sInv G_mid = sInv F_mid := by
  let I : Fin 3 → Set ℝ := ![I_top, I_mid, I_bot]
  let F' : Fin 3 → MSeries C R := ![F_top, F_mid, sMul F_bot B]; let G' : Fin 3 → MSeries C R := ![G_top, G_mid, G_bot]
  have hu := ordered_slope_factorization_unique t I
    (fun r₁ r₂ _ => by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [I, Disjoint.symm]) F' G'
    (fun r => by fin_cases r; exacts [hFt0, hFm0, sMul_isUnit hFb0 hB0]) (fun r => by fin_cases r <;> assumption)
    (fun r => by fin_cases r; exacts [hFtI, hFmI, sMul_hasSlopeIn t hI_bot hFb0 hB0 hFbI hBI])
    (fun r => by fin_cases r <;> assumption)
    (by simp only [sListProd, F', G', Matrix.cons_val_zero, Matrix.cons_val_succ, sMul_sOne]
        rw [← sMul_assoc, ← sMul_assoc, sMul_assoc F_top F_mid F_bot, heq])
  exact ⟨(congrFun hu 0).symm, (congrFun hu 1).symm, (congrFun hu 2).symm, congrArg sInv (congrFun hu 1).symm⟩

end OrderedSlopeFactorization

/-- Paired row/column permutation action `(σp, σq) • W` on `Fin m → Fin n → ℝ`. -/
def permMat {m n : ℕ} (σp : Equiv.Perm (Fin m)) (σq : Equiv.Perm (Fin n))
    (W : Fin m → Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i j => W (σp.symm i) (σq.symm j)

end Relic.Foundations.HermiteIdempotentPurification
