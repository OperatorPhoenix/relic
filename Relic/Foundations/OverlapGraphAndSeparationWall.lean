import Mathlib
import Relic.Foundations.MarginBallCore

/-!
# Cover Overlap Graph, Separation-Wall Disconnection and Perturbation Stability Radius `η*`

Defines `OverlapAdj`, `CoverWalk`, `ballSlack`, and `coverStabilityRadius`, proves computable
Euclidean overlap (`overlap_of_dist_le_sum_radii`), certified path-connectedness along cover walks
(`certified_path_connected_of_coverWalk`, `certified_path_connected_in_cover_union`), IVT-based
separation-wall disconnection and non-convexity (`certified_separation_wall_disconnection`,
`certified_hyperplane_wall_disconnection`, `certified_separation_wall_not_pathConnected`,
`certified_separation_wall_not_convex`), and topological perturbation stability within `η*`
(`certified_cover_topological_stability`, `multiclass_score_perturbation_stability`).
-/

namespace Relic.Foundations.OverlapGraphAndSeparationWall
open Relic.Foundations.MarginBallCore

set_option autoImplicit false

open scoped BigOperators
open Finset Metric

section OverlapGraphAndSeparationWall

variable {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cover Overlap Graph Adjacency (`i ~ j`):**
Two balls `i, j ∈ S` are adjacent in the certified nerve's 1-skeleton iff they carry the same
label and their closed metric balls have nonempty intersection. -/
def OverlapAdj (C : BallCover E Y I) (S : Finset I) (i j : I) : Prop :=
  i ∈ S ∧ j ∈ S ∧ C.label i = C.label j ∧
    (Metric.closedBall (C.center i) (C.radius i) ∩
      Metric.closedBall (C.center j) (C.radius j)).Nonempty

/-- Finite walk in the Cover Overlap Graph on `S`. -/
inductive CoverWalk (C : BallCover E Y I) (S : Finset I) : I → I → Prop
  | refl {i : I} (hi : i ∈ S) : CoverWalk C S i i
  | step {i j k : I} (hadj : OverlapAdj C S i j) (hrest : CoverWalk C S j k) :
      CoverWalk C S i k

omit [NormedSpace ℝ E] in
theorem overlapAdj_symm {C : BallCover E Y I} {S : Finset I} {i j : I}
    (h : OverlapAdj C S i j) : OverlapAdj C S j i :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Set.inter_comm]; exact h.2.2.2⟩

/-- **Computable Euclidean Overlap Criterion (`‖c₁ - c₂‖ ≤ r₁ + r₂`):**
Two closed balls of nonnegative radii `r₁, r₂` intersect whenever `‖c₁ - c₂‖ ≤ r₁ + r₂`. -/
theorem overlap_of_dist_le_sum_radii {c₁ c₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hdist : ‖c₁ - c₂‖ ≤ r₁ + r₂) :
    (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty := by
  rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with hsum0 | hsum_pos
  · have hr10 : r₁ = 0 := by linarith
    have hr20 : r₂ = 0 := by linarith
    have heq : c₁ = c₂ := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    exact ⟨c₁, by simp [hr10], by simp [heq, hr20]⟩
  · set α : ℝ := r₂ / (r₁ + r₂); set β : ℝ := r₁ / (r₁ + r₂)
    have hα_nn : 0 ≤ α := div_nonneg hr₂ hsum_pos.le
    have hβ_nn : 0 ≤ β := div_nonneg hr₁ hsum_pos.le
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hsum_pos.ne']; ring
    set p : E := α • c₁ + β • c₂
    have hp1 : p - c₁ = β • (c₂ - c₁) := by
      calc p - c₁ = (α • c₁ + β • c₂) - (α + β) • c₁ := by rw [hαβ, one_smul]
        _ = β • (c₂ - c₁) := by rw [add_smul, smul_sub]; abel
    have hp2 : p - c₂ = α • (c₁ - c₂) := by
      calc p - c₂ = (α • c₁ + β • c₂) - (α + β) • c₂ := by rw [hαβ, one_smul]
        _ = α • (c₁ - c₂) := by rw [add_smul, smul_sub]; abel
    refine ⟨p, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, hp1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ_nn, norm_sub_rev]
      exact (mul_le_mul_of_nonneg_left hdist hβ_nn).trans_eq (by dsimp only [β]; field_simp [hsum_pos.ne'])
    · rw [Metric.mem_closedBall, dist_eq_norm, hp2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
      exact (mul_le_mul_of_nonneg_left hdist hα_nn).trans_eq (by dsimp only [α]; field_simp [hsum_pos.ne'])

/-- Computable `OverlapAdj` edge certificate from equal labels and `‖c_i - c_j‖ ≤ r_i + r_j`. -/
theorem overlapAdj_of_dist_le_sum_radii {C : BallCover E Y I} {S : Finset I} {i j : I}
    (hi : i ∈ S) (hj : j ∈ S) (hlab : C.label i = C.label j)
    (hri : 0 ≤ C.radius i) (hrj : 0 ≤ C.radius j)
    (hdist : ‖C.center i - C.center j‖ ≤ C.radius i + C.radius j) :
    OverlapAdj C S i j :=
  ⟨hi, hj, hlab, overlap_of_dist_le_sum_radii hri hrj hdist⟩

omit [NormedSpace ℝ E] in
theorem coverWalk_trans {C : BallCover E Y I} {S : Finset I} {i j k : I}
    (h1 : CoverWalk C S i j) (h2 : CoverWalk C S j k) : CoverWalk C S i k := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact CoverWalk.step hadj (ih h2)

omit [NormedSpace ℝ E] in
theorem coverWalk_symm {C : BallCover E Y I} {S : Finset I} {i j : I}
    (h : CoverWalk C S i j) : CoverWalk C S j i := by
  induction h with
  | refl hi => exact CoverWalk.refl hi
  | step hadj _ ih => exact coverWalk_trans ih (CoverWalk.step (overlapAdj_symm hadj) (CoverWalk.refl hadj.1))

omit [NormedSpace ℝ E] in
theorem coverWalk_label_eq {C : BallCover E Y I} {S : Finset I} {i j : I}
    (h : CoverWalk C S i j) : C.label i = C.label j := by
  induction h with
  | refl _ => rfl
  | step hadj _ ih => exact hadj.2.2.1.trans ih

/-- Every closed ball in a real normed space is path-connected (`convex_closedBall`). -/
theorem joinedIn_closedBall (c : E) (r : ℝ) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ Metric.closedBall c r) (hx₂ : x₂ ∈ Metric.closedBall c r) :
    JoinedIn (Metric.closedBall c r) x₁ x₂ :=
  ((convex_closedBall c r).isPathConnected ⟨x₁, hx₁⟩).joinedIn x₁ hx₁ x₂ hx₂

/-- Single overlap edge certifies `JoinedIn (decisionCell D (C.label i)) x₁ x₂`. -/
theorem joinedIn_of_overlapAdj {D : E → Y} {C : BallCover E Y I} {S : Finset I}
    (hsound : ∀ k ∈ S, Metric.closedBall (C.center k) (C.radius k) ⊆ decisionCell D (C.label k))
    {i j : I} (hadj : OverlapAdj C S i j)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ Metric.closedBall (C.center i) (C.radius i))
    (hx₂ : x₂ ∈ Metric.closedBall (C.center j) (C.radius j)) :
    JoinedIn (decisionCell D (C.label i)) x₁ x₂ := by
  rcases hadj.2.2.2 with ⟨p, hpi, hpj⟩
  exact ((joinedIn_closedBall _ _ hx₁ hpi).mono (hsound i hadj.1)).trans
    ((joinedIn_closedBall _ _ hpj hx₂).mono (hadj.2.2.1 ▸ hsound j hadj.2.1))

/-- **Cover-Localized Path Certificate:**
Every finite walk `CoverWalk C S i j` certifies a continuous path staying inside
`decisionCell D (C.label i) ∩ (⋃ k ∈ S, closedBall (C.center k) (C.radius k))`. -/
theorem certified_path_connected_in_cover_union {D : E → Y} {C : BallCover E Y I} {S : Finset I}
    (hsound : ∀ k ∈ S, Metric.closedBall (C.center k) (C.radius k) ⊆ decisionCell D (C.label k))
    {i j : I} (hwalk : CoverWalk C S i j) :
    ∀ {x₁ x₂ : E},
      x₁ ∈ Metric.closedBall (C.center i) (C.radius i) →
      x₂ ∈ Metric.closedBall (C.center j) (C.radius j) →
      JoinedIn (decisionCell D (C.label i) ∩
        ⋃ k ∈ S, Metric.closedBall (C.center k) (C.radius k)) x₁ x₂ := by
  have hball_sub : ∀ k ∈ S, Metric.closedBall (C.center k) (C.radius k) ⊆
      decisionCell D (C.label k) ∩ ⋃ m ∈ S, Metric.closedBall (C.center m) (C.radius m) :=
    fun k hk _ hx => ⟨hsound k hk hx, Set.mem_biUnion hk hx⟩
  induction hwalk with
  | refl hi => intro x₁ x₂ hx₁ hx₂; exact (joinedIn_closedBall _ _ hx₁ hx₂).mono (hball_sub _ hi)
  | @step i j k hadj _ ih =>
    intro x₁ x₂ hx₁ hx₂; rcases hadj.2.2.2 with ⟨p, hpi, hpj⟩
    exact ((joinedIn_closedBall _ _ hx₁ hpi).mono (hball_sub i hadj.1)).trans (hadj.2.2.1 ▸ ih hpj hx₂)

/-- **Certified Path-Connectedness from Any Finite Overlap-Graph Walk (`CoverWalk` → `JoinedIn`).** -/
theorem certified_path_connected_of_coverWalk {D : E → Y} {C : BallCover E Y I} {S : Finset I}
    (hsound : ∀ k ∈ S, Metric.closedBall (C.center k) (C.radius k) ⊆ decisionCell D (C.label k))
    {i j : I} (hwalk : CoverWalk C S i j) :
    ∀ {x₁ x₂ : E},
      x₁ ∈ Metric.closedBall (C.center i) (C.radius i) →
      x₂ ∈ Metric.closedBall (C.center j) (C.radius j) →
      JoinedIn (decisionCell D (C.label i)) x₁ x₂ := fun hx₁ hx₂ =>
  (certified_path_connected_in_cover_union hsound hwalk hx₁ hx₂).mono Set.inter_subset_left

omit [NormedSpace ℝ E] in
/-- **Certified Separation-Wall Disconnection Theorem (via IVT):**
If a continuous separating functional `φ : E → ℝ` satisfies `φ x₁ < t < φ x₂` and the slice
`{x ∈ K | φ x = t}` is covered by certified opposite-label balls `W`, then no continuous path in
`decisionCell D y ∩ K` can connect `x₁` and `x₂`. -/
theorem certified_separation_wall_disconnection {D : E → Y} {y : Y} {K : Set E} {W : Finset I}
    {C : BallCover E Y I} (φ : E → ℝ) (hφ : Continuous φ) {t : ℝ} {x₁ x₂ : E}
    (h1 : φ x₁ < t) (h2 : t < φ x₂)
    (hwall : ∀ x ∈ K, φ x = t → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i))
    (hsound : ∀ i ∈ W, Metric.closedBall (C.center i) (C.radius i) ⊆ decisionCell D (C.label i))
    (hdiff : ∀ i ∈ W, C.label i ≠ y) :
    ¬ JoinedIn (decisionCell D y ∩ K) x₁ x₂ := by
  rintro ⟨γ, hγ⟩
  let g : ℝ → ℝ := fun s => φ (γ (Set.projIcc (0 : ℝ) 1 zero_le_one s))
  have hg0 : g 0 = φ x₁ := by
    dsimp only [g]; rw [Set.projIcc_left (a := (0 : ℝ)) (b := 1) zero_le_one]; exact congrArg φ γ.source
  have hg1 : g 1 = φ x₂ := by
    dsimp only [g]; rw [Set.projIcc_right (a := (0 : ℝ)) (b := 1) zero_le_one]; exact congrArg φ γ.target
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (hφ.comp (γ.continuous.comp continuous_projIcc)).continuousOn
  rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont
    (⟨by linarith, by linarith⟩ : t ∈ Set.Icc (g 0) (g 1)) with ⟨s, _, hgs⟩
  let u : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one s
  rcases hwall (γ u) (hγ u).2 hgs with ⟨i, hi, hball⟩
  exact hdiff i hi ((hsound i hi hball).symm.trans (hγ u).1)

/-- **Certified Linear Hyperplane Separation-Wall Disconnection Corollary.** -/
theorem certified_hyperplane_wall_disconnection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : V → Y} {y : Y} {K : Set V} {W : Finset I} {C : BallCover V Y I}
    (u : V) {t : ℝ} {x₁ x₂ : V}
    (h1 : inner ℝ u x₁ < t) (h2 : t < inner ℝ u x₂)
    (hwall : ∀ x ∈ K, inner ℝ u x = t → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i))
    (hsound : ∀ i ∈ W, Metric.closedBall (C.center i) (C.radius i) ⊆ decisionCell D (C.label i))
    (hdiff : ∀ i ∈ W, C.label i ≠ y) :
    ¬ JoinedIn (decisionCell D y ∩ K) x₁ x₂ :=
  certified_separation_wall_disconnection (fun x => inner ℝ u x)
    (continuous_const.inner continuous_id) h1 h2 hwall hsound hdiff

omit [NormedSpace ℝ E] in
/-- **Certified Non-Path-Connectedness Witness.** -/
theorem certified_separation_wall_not_pathConnected {D : E → Y} {y : Y} {K : Set E} {W : Finset I}
    {C : BallCover E Y I} (φ : E → ℝ) (hφ : Continuous φ) {t : ℝ} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ decisionCell D y ∩ K) (hx₂ : x₂ ∈ decisionCell D y ∩ K)
    (h1 : φ x₁ < t) (h2 : t < φ x₂)
    (hwall : ∀ x ∈ K, φ x = t → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i))
    (hsound : ∀ i ∈ W, Metric.closedBall (C.center i) (C.radius i) ⊆ decisionCell D (C.label i))
    (hdiff : ∀ i ∈ W, C.label i ≠ y) :
    ¬ IsPathConnected (decisionCell D y ∩ K) := fun hpc =>
  certified_separation_wall_disconnection φ hφ h1 h2 hwall hsound hdiff (hpc.joinedIn x₁ hx₁ x₂ hx₂)

/-- **Certified Non-Convexity Obstruction (Substrate-Agnostic Linear Non-Realizability).** -/
theorem certified_separation_wall_not_convex {D : E → Y} {y : Y} {K : Set E} {W : Finset I}
    {C : BallCover E Y I} (φ : E → ℝ) (hφ : Continuous φ) {t : ℝ} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ decisionCell D y ∩ K) (hx₂ : x₂ ∈ decisionCell D y ∩ K)
    (h1 : φ x₁ < t) (h2 : t < φ x₂)
    (hwall : ∀ x ∈ K, φ x = t → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i))
    (hsound : ∀ i ∈ W, Metric.closedBall (C.center i) (C.radius i) ⊆ decisionCell D (C.label i))
    (hdiff : ∀ i ∈ W, C.label i ≠ y) :
    ¬ Convex ℝ (decisionCell D y ∩ K) ∧ (Convex ℝ K → ¬ Convex ℝ (decisionCell D y)) := by
  have hnot : ¬ Convex ℝ (decisionCell D y ∩ K) := fun hconv =>
    certified_separation_wall_not_pathConnected φ hφ hx₁ hx₂ h1 h2 hwall hsound hdiff
      (hconv.isPathConnected ⟨x₁, hx₁⟩)
  exact ⟨hnot, fun hK hD => hnot (hD.inter hK)⟩

end OverlapGraphAndSeparationWall

section TopologicalStability

variable {E Y I : Type*} [NormedAddCommGroup E]

/-- Per-ball certified Lipschitz margin slack `M_i(c_i) - L r_i`. -/
def ballSlack (M : I → E → ℝ) (L : ℝ) (C : BallCover E Y I) (i : I) : ℝ :=
  M i (C.center i) - L * C.radius i

/-- **Topological Perturbation Stability Radius `η*`:**
`η* = min_{i ∈ S} (M_i(c_i) - L r_i)` across a finite nonempty certified cover `S`. -/
noncomputable def coverStabilityRadius (M : I → E → ℝ) (L : ℝ) (C : BallCover E Y I)
    (S : Finset I) (hS : S.Nonempty) : ℝ :=
  S.inf' hS (ballSlack M L C)

theorem coverStabilityRadius_pos (M : I → E → ℝ) (L : ℝ) (C : BallCover E Y I)
    (S : Finset I) (hS : S.Nonempty)
    (hmargin : ∀ i ∈ S, L * C.radius i < M i (C.center i)) :
    0 < coverStabilityRadius M L C S hS := by
  unfold coverStabilityRadius ballSlack; rw [Finset.lt_inf'_iff]
  exact fun i hi => by linarith [hmargin i hi]

theorem coverStabilityRadius_le_ballSlack (M : I → E → ℝ) (L : ℝ) (C : BallCover E Y I)
    (S : Finset I) (hS : S.Nonempty) {i : I} (hi : i ∈ S) :
    coverStabilityRadius M L C S hS ≤ ballSlack M L C i :=
  Finset.inf'_le (ballSlack M L C) hi

/-- **Uniform Perturbation Margin Positivity Within `η*`.** -/
theorem perturbed_ball_margin_pos {M M' : I → E → ℝ} {C : BallCover E Y I}
    {S : Finset I} (hS : S.Nonempty) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i ∈ S, ∀ x y : E, |M i x - M i y| ≤ L * ‖x - y‖)
    (hpert : ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      |M' i x - M i x| < coverStabilityRadius M L C S hS) :
    ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i), 0 < M' i x := fun i hi x hx => by
  have hslack := lipschitz_margin_ball_slack hL (hLip i hi) x hx
  have hη_le : coverStabilityRadius M L C S hS ≤ M i (C.center i) - L * C.radius i :=
    coverStabilityRadius_le_ballSlack M L C S hS hi
  linarith [(abs_lt.mp (hpert i hi x hx)).1]

/-- **Master Topological Stability Theorem (`certified_cover_topological_stability`):**
Any perturbation within `η*` preserves every ball's label, zero missed islands, every `CoverWalk`
path certificate, and every opposite-label separation wall verbatim. -/
theorem certified_cover_topological_stability [NormedSpace ℝ E]
    {M M' : I → E → ℝ} {D' : E → Y} {K : Set E} {C : BallCover E Y I}
    {S : Finset I} (hS : S.Nonempty) {L : ℝ} (hL : 0 ≤ L)
    (hcov : K ⊆ ⋃ i ∈ S, Metric.closedBall (C.center i) (C.radius i))
    (hLip : ∀ i ∈ S, ∀ x y : E, |M i x - M i y| ≤ L * ‖x - y‖)
    (hD' : ∀ i ∈ S, ∀ x : E, 0 < M' i x → D' x = C.label i)
    (hpert : ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      |M' i x - M i x| < coverStabilityRadius M L C S hS) :
    IsCertifiedCover D' K S C ∧
      (∀ x ∈ K, ∃ i ∈ S, x ∈ Metric.closedBall (C.center i) (C.radius i) ∧ D' x = C.label i) ∧
      (∀ {i j : I}, CoverWalk C S i j → ∀ {x₁ x₂ : E},
        x₁ ∈ Metric.closedBall (C.center i) (C.radius i) →
        x₂ ∈ Metric.closedBall (C.center j) (C.radius j) →
        JoinedIn (decisionCell D' (C.label i)) x₁ x₂) ∧
      (∀ (y : Y) (W : Finset I), W ⊆ S → (∀ i ∈ W, C.label i ≠ y) →
        ∀ (φ : E → ℝ), Continuous φ → ∀ {t : ℝ} {x₁ x₂ : E},
          φ x₁ < t → t < φ x₂ →
          (∀ x ∈ K, φ x = t → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i)) →
          ¬ JoinedIn (decisionCell D' y ∩ K) x₁ x₂) := by
  have hsound' : ∀ i ∈ S, Metric.closedBall (C.center i) (C.radius i) ⊆ decisionCell D' (C.label i) :=
    fun i hi x hx => hD' i hi x (perturbed_ball_margin_pos hS hL hLip hpert i hi x hx)
  exact ⟨⟨hcov, hsound'⟩, zero_missed_island_of_finite_cover ⟨hcov, hsound'⟩,
    fun {_ _} hwalk {_ _} hx₁ hx₂ => certified_path_connected_of_coverWalk hsound' hwalk hx₁ hx₂,
    fun y W hWS hdiff φ hφ _ _ _ h1 h2 hwall =>
      certified_separation_wall_disconnection φ hφ h1 h2 hwall (fun i hi => hsound' i (hWS hi)) hdiff⟩

/-- **Multi-Class Score Perturbation Stability Corollary (`η* / 2`).** -/
theorem multiclass_score_perturbation_stability [Fintype Y] [DecidableEq Y]
    {s s' : Y → E → ℝ} {C : BallCover E Y I} {S : Finset I} (hS : S.Nonempty)
    (hy : ∀ y : Y, (Finset.univ.erase y).Nonempty)
    {L_s : ℝ} (hL : 0 ≤ L_s)
    (hLip : ∀ c : Y, ∀ x₁ x₂ : E, |s c x₁ - s c x₂| ≤ L_s * ‖x₁ - x₂‖)
    (hpert : ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i), ∀ c : Y,
      |s' c x - s c x| <
        coverStabilityRadius (fun j => winnerMargin s (C.label j) (hy (C.label j)))
          (2 * L_s) C S hS / 2) :
    ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      IsStrictWinner s' (C.label i) x := by
  let M : I → E → ℝ := fun j => winnerMargin s (C.label j) (hy (C.label j))
  let M' : I → E → ℝ := fun j => winnerMargin s' (C.label j) (hy (C.label j))
  have hpertM : ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      |M' i x - M i x| < coverStabilityRadius M (2 * L_s) C S hS := fun i hi x hx => by
    set η := coverStabilityRadius M (2 * L_s) C S hS
    have hone : ∀ (a b : Y → E → ℝ), (∀ c : Y, |a c x - b c x| < η / 2) →
        winnerMargin a (C.label i) (hy (C.label i)) x - winnerMargin b (C.label i) (hy (C.label i)) x < η :=
      fun a b hab => by
        obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' (hy (C.label i)) (fun j => b (C.label i) x - b j x)
        have hle_a : winnerMargin a (C.label i) (hy (C.label i)) x ≤ a (C.label i) x - a j₀ x :=
          Finset.inf'_le (fun j => a (C.label i) x - a j x) hj₀
        have hwb : winnerMargin b (C.label i) (hy (C.label i)) x = b (C.label i) x - b j₀ x := hmin
        linarith [(abs_lt.mp (hab (C.label i))).2, (abs_lt.mp (hab j₀)).1]
    rw [abs_lt]
    exact ⟨by linarith [hone s s' (fun c => by rw [abs_sub_comm]; exact hpert i hi x hx c)],
      hone s' s (hpert i hi x hx)⟩
  have hpos := perturbed_ball_margin_pos (M := M) (M' := M') hS (by linarith : 0 ≤ 2 * L_s)
    (fun i _ => multiclass_winnerMargin_lipschitz s (C.label i) (hy (C.label i)) hLip) hpertM
  exact fun i hi x hx => (multiclass_winnerMargin_pos_iff s' (C.label i) (hy (C.label i)) x).mp (hpos i hi x hx)

end TopologicalStability

end Relic.Foundations.OverlapGraphAndSeparationWall
