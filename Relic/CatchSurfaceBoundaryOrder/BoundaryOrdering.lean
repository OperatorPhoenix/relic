import Mathlib
import Relic.Foundations.ControlFlipLaw

/-!
# Catch-Surface Boundary Order: Strict Three-Boundary Ordering & Silent-Proxy Interval

Compact-interval first-crossing calculus (`firstCrossOn`, `firstCrossOn_spec`), strict
dominance ordering `r_T < r_D < r_E` with positive Silent-Proxy Interval (`Δr_silent = r_D - r_T > 0`),
quantitative Lipschitz lower bound `M_D(r_T) / L_D ≤ r_D - r_T`, affine closed-form boundary
ratios with post-saturation evaluator lock, direct `ControlFlipLaw` (`C100`) certified-no-flip
silent-failure bridge, and Section 1 non-vacuity witness.
-/

set_option autoImplicit false

namespace Relic.CatchSurfaceBoundaryOrder

open scoped BigOperators
open Finset Filter Topology
open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw
open Relic.Foundations.ControlFlipLaw

section BoundaryOrdering

/-- Compact-interval first crossing time `r = inf {t ∈ [a, b] | f t ≤ 0}`. -/
noncomputable def firstCrossOn (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Set.Icc a b ∧ f t ≤ 0}

private lemma crossingSet_isClosed {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    IsClosed {t : ℝ | t ∈ Set.Icc a b ∧ f t ≤ 0} :=
  hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

/-- Under continuity on `[a, b]` with `f a > 0` and `f b ≤ 0`, the first crossing lies in `(a, b]`,
hits an exact zero `f r = 0`, and `f` stays strictly positive on `[a, r)`. -/
theorem firstCrossOn_spec {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : 0 < f a) (hb : f b ≤ 0) :
    firstCrossOn f a b ∈ Set.Ioc a b ∧
      f (firstCrossOn f a b) = 0 ∧
      ∀ t ∈ Set.Ico a (firstCrossOn f a b), 0 < f t := by
  set S : Set ℝ := {t : ℝ | t ∈ Set.Icc a b ∧ f t ≤ 0}
  have hS_bdd : BddBelow S := ⟨a, fun _ ht => ht.1.1⟩
  have hmem : firstCrossOn f a b ∈ S :=
    (crossingSet_isClosed hf).csInf_mem ⟨b, ⟨hab.le, le_rfl⟩, hb⟩ hS_bdd
  have hr_gt : a < firstCrossOn f a b :=
    lt_of_le_of_ne hmem.1.1 fun heq => by have hfr := hmem.2; rw [← heq] at hfr; linarith
  have hpos_before : ∀ t ∈ Set.Ico a (firstCrossOn f a b), 0 < f t := fun t ht => by
    by_contra hnot; push Not at hnot
    have hle : firstCrossOn f a b ≤ t :=
      csInf_le hS_bdd (show t ∈ S from ⟨⟨ht.1, le_trans ht.2.le hmem.1.2⟩, hnot⟩)
    linarith [ht.2]
  have hfr_eq : f (firstCrossOn f a b) = 0 := by
    by_contra hne
    have hnhds := (hf (firstCrossOn f a b) hmem.1).preimage_mem_nhdsWithin
      (isOpen_Iio.mem_nhds (lt_of_le_of_ne hmem.2 hne))
    rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨ε, hε, hball⟩
    set t₀ : ℝ := max a (firstCrossOn f a b - ε / 2)
    have ht₀_lt : t₀ < firstCrossOn f a b := max_lt hr_gt (by linarith)
    have hdist : dist t₀ (firstCrossOn f a b) < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
      linarith [le_max_right a (firstCrossOn f a b - ε / 2)]
    have hft₀_neg : f t₀ < 0 := hball ⟨hdist, ⟨le_max_left _ _, le_trans ht₀_lt.le hmem.1.2⟩⟩
    linarith [hpos_before t₀ ⟨le_max_left _ _, ht₀_lt⟩]
  exact ⟨⟨hr_gt, hmem.1.2⟩, hfr_eq, hpos_before⟩

/-- **Strict First-Crossing Dominance Lemma:** if `f < g` everywhere on `[a, b]`, `f a > 0`, and
`g b ≤ 0`, then `f` strictly crosses zero before `g`: `firstCrossOn f a b < firstCrossOn g a b`. -/
theorem firstCrossOn_strict_lt_of_dom {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfa : 0 < f a) (hgb : g b ≤ 0)
    (hdom : ∀ t ∈ Set.Icc a b, f t < g t) :
    firstCrossOn f a b < firstCrossOn g a b := by
  have hspec_f := firstCrossOn_spec hab hf hfa (le_trans (hdom b ⟨hab.le, le_rfl⟩).le hgb)
  have hspec_g := firstCrossOn_spec hab hg (lt_trans hfa (hdom a ⟨le_rfl, hab.le⟩)) hgb
  have hrg_in : firstCrossOn g a b ∈ Set.Icc a b := ⟨hspec_g.1.1.le, hspec_g.1.2⟩
  have hfrg_neg : f (firstCrossOn g a b) < 0 := by linarith [hdom _ hrg_in, hspec_g.2.1]
  have hle : firstCrossOn f a b ≤ firstCrossOn g a b :=
    csInf_le ⟨a, fun _ ht => ht.1.1⟩ ⟨hrg_in, hfrg_neg.le⟩
  exact lt_of_le_of_ne hle fun heq => by linarith [heq ▸ hspec_f.2.1]

/-- **Strict Three-Boundary Ordering & Positive Silent-Proxy Interval (`B3.C3–C4`, Deduction #3):**
For ANY three continuous trajectories `V_T` (truth viability), `M_D` (visible decision margin),
and `S_E` (evaluator signal) on `[a, b]` (`a < b`) satisfying `V_T a > 0`, `S_E b ≤ 0`, and
strict wedge ordering `V_T t < M_D t < S_E t` on `[a, b]`:
1. The first-crossing boundaries obey the strict chain `a < r_T < r_D < r_E ≤ b`;
2. All three hit exact zeros `V_T r_T = 0`, `M_D r_D = 0`, `S_E r_E = 0`;
3. Both the Silent-Proxy Interval `Δr_silent = r_D - r_T > 0` and the Evaluator-Lag Interval
   `r_E - r_D > 0` are strictly positive;
4. If `V_T` stays strictly negative after `r_T` on `(r_T, r_D)`, then across the ENTIRE open
   Silent-Proxy Interval `(r_T, r_D)`, truth has failed (`V_T t < 0`) while BOTH decision
   (`M_D t > 0`) and evaluator (`S_E t > 0`) remain strictly positive/green! -/
theorem strict_three_boundary_ordering {V_T M_D S_E : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hV : ContinuousOn V_T (Set.Icc a b))
    (hM : ContinuousOn M_D (Set.Icc a b))
    (hE : ContinuousOn S_E (Set.Icc a b))
    (hVa : 0 < V_T a) (hEb : S_E b ≤ 0)
    (hVM : ∀ t ∈ Set.Icc a b, V_T t < M_D t)
    (hME : ∀ t ∈ Set.Icc a b, M_D t < S_E t) :
    let r_T := firstCrossOn V_T a b
    let r_D := firstCrossOn M_D a b
    let r_E := firstCrossOn S_E a b
    a < r_T ∧ r_T < r_D ∧ r_D < r_E ∧ r_E ≤ b ∧
      V_T r_T = 0 ∧ M_D r_D = 0 ∧ S_E r_E = 0 ∧
      0 < r_D - r_T ∧ 0 < r_E - r_D ∧
      ∀ t ∈ Set.Ioo r_T r_D, 0 < M_D t ∧ 0 < S_E t := by
  have hMa : 0 < M_D a := lt_trans hVa (hVM a ⟨le_rfl, hab.le⟩)
  have hMb : M_D b ≤ 0 := le_trans (hME b ⟨hab.le, le_rfl⟩).le hEb
  have hspecV := firstCrossOn_spec hab hV hVa (le_trans (hVM b ⟨hab.le, le_rfl⟩).le hMb)
  have hspecM := firstCrossOn_spec hab hM hMa hMb
  have hspecE := firstCrossOn_spec hab hE (lt_trans hMa (hME a ⟨le_rfl, hab.le⟩)) hEb
  have hTD := firstCrossOn_strict_lt_of_dom hab hV hM hVa hMb hVM
  have hDE := firstCrossOn_strict_lt_of_dom hab hM hE hMa hEb hME
  refine ⟨hspecV.1.1, hTD, hDE, hspecE.1.2, hspecV.2.1, hspecM.2.1, hspecE.2.1,
    sub_pos.mpr hTD, sub_pos.mpr hDE, fun t ht => ?_⟩
  have ht_ge_a : a ≤ t := le_trans hspecV.1.1.le ht.1.le
  exact ⟨hspecM.2.2 t ⟨ht_ge_a, ht.2⟩, hspecE.2.2 t ⟨ht_ge_a, lt_trans ht.2 hDE⟩⟩

/-- **Strict Silent-Proxy Failure Corollary (Antitone Truth):** when `V_T` is strictly decreasing
on `[a, b]`, EVERY point `t ∈ (r_T, r_D)` simultaneously exhibits strict truth failure
(`V_T t < 0`), unchanged positive decision (`M_D t > 0`), and positive green evaluator (`S_E t > 0`). -/
theorem silent_proxy_interval_all_fail_silently {V_T M_D S_E : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hV : ContinuousOn V_T (Set.Icc a b))
    (hM : ContinuousOn M_D (Set.Icc a b))
    (hE : ContinuousOn S_E (Set.Icc a b))
    (hV_anti : StrictAntiOn V_T (Set.Icc a b))
    (hVa : 0 < V_T a) (hEb : S_E b ≤ 0)
    (hVM : ∀ t ∈ Set.Icc a b, V_T t < M_D t)
    (hME : ∀ t ∈ Set.Icc a b, M_D t < S_E t) :
    let r_T := firstCrossOn V_T a b
    let r_D := firstCrossOn M_D a b
    0 < r_D - r_T ∧
      ∀ t ∈ Set.Ioo r_T r_D, V_T t < 0 ∧ 0 < M_D t ∧ 0 < S_E t := by
  have hord := strict_three_boundary_ordering hab hV hM hE hVa hEb hVM hME
  dsimp only at hord ⊢
  rcases hord with ⟨haT, hTD, hDE, hEb', hVT0, _, _, hpos_sil, _, hgreen⟩
  refine ⟨hpos_sil, fun t ht => ⟨?_, (hgreen t ht).1, (hgreen t ht).2⟩⟩
  have hT_in : firstCrossOn V_T a b ∈ Set.Icc a b := ⟨haT.le, le_trans hTD.le (le_trans hDE.le hEb')⟩
  have ht_in : t ∈ Set.Icc a b := ⟨le_trans haT.le ht.1.le, le_trans ht.2.le (le_trans hDE.le hEb')⟩
  linarith [hV_anti hT_in ht_in ht.1]

/-- **Quantitative Lipschitz Lower Bound on Silent-Proxy Width (`Δr_silent ≥ M_D(r_T) / L_D`):**
If `M_D` is `L_D`-Lipschitz (`L_D > 0`) on `[a, b]`, the Silent-Proxy Interval width is bounded
below by the decision-truth buffer at truth failure divided by `L_D`. Thus slower/smoother visible
decision metrics or larger decision buffers strictly widen the silent-failure hazard window. -/
theorem silent_proxy_width_lipschitz_lower_bound {V_T M_D : ℝ → ℝ} {a b L_D : ℝ}
    (hab : a < b) (hL : 0 < L_D)
    (hV : ContinuousOn V_T (Set.Icc a b))
    (hM : ContinuousOn M_D (Set.Icc a b))
    (hLip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |M_D x - M_D y| ≤ L_D * |x - y|)
    (hVa : 0 < V_T a) (hMb : M_D b ≤ 0)
    (hVM : ∀ t ∈ Set.Icc a b, V_T t < M_D t) :
    let r_T := firstCrossOn V_T a b
    let r_D := firstCrossOn M_D a b
    0 < M_D r_T / L_D ∧ M_D r_T / L_D ≤ r_D - r_T := by
  have hspecV := firstCrossOn_spec hab hV hVa (le_trans (hVM b ⟨hab.le, le_rfl⟩).le hMb)
  have hspecM := firstCrossOn_spec hab hM (lt_trans hVa (hVM a ⟨le_rfl, hab.le⟩)) hMb
  have hTD := firstCrossOn_strict_lt_of_dom hab hV hM hVa hMb hVM
  set r_T := firstCrossOn V_T a b
  set r_D := firstCrossOn M_D a b
  have hM_rT_pos : 0 < M_D r_T := by linarith [hVM r_T ⟨hspecV.1.1.le, hspecV.1.2⟩, hspecV.2.1]
  have hlip := hLip r_T ⟨hspecV.1.1.le, hspecV.1.2⟩ r_D ⟨hspecM.1.1.le, hspecM.1.2⟩
  rw [hspecM.2.1, sub_zero, abs_of_pos hM_rT_pos,
    show |r_T - r_D| = r_D - r_T by rw [abs_of_neg (sub_neg.mpr hTD)]; ring] at hlip
  exact ⟨div_pos hM_rT_pos hL, (div_le_iff₀ hL).mpr (by linarith)⟩

/-- **Affine / State-Fiber Closed-Form Boundary Law:**
Along any affine state trajectory with linear truth `α_T - β_T t`, decision `α_D - β_D t`, and
gated evaluator `max (α_E - β_E t) 0` (`α_i, β_i > 0`), the exact boundary ordering
`r_T < r_D < r_E` holds iff `α_T / β_T < α_D / β_D < α_E / β_E`, with exact Silent-Proxy
width `Δr_silent = (α_D β_T - α_T β_D) / (β_T β_D) > 0`, and post-saturation flat evaluator
lock (`max (α_E - β_E t) 0 = 0`) for all `t ≥ α_E / β_E` while truth and decision remain negative! -/
theorem affine_three_boundary_and_gated_saturation
    {α_T β_T α_D β_D α_E β_E : ℝ}
    (hαT : 0 < α_T) (hβT : 0 < β_T)
    (hβD : 0 < β_D) (hβE : 0 < β_E)
    (hTD : α_T / β_T < α_D / β_D)
    (hDE : α_D / β_D < α_E / β_E) :
    let r_T := α_T / β_T
    let r_D := α_D / β_D
    let r_E := α_E / β_E
    0 < r_T ∧ r_T < r_D ∧ r_D < r_E ∧
      r_D - r_T = (α_D * β_T - α_T * β_D) / (β_T * β_D) ∧
      0 < r_D - r_T ∧
      (∀ t ∈ Set.Ioo r_T r_D,
        α_T - β_T * t < 0 ∧ 0 < α_D - β_D * t ∧ 0 < max (α_E - β_E * t) 0) ∧
      (∀ t ∈ Set.Ioo r_D r_E,
        α_T - β_T * t < 0 ∧ α_D - β_D * t < 0 ∧ 0 < max (α_E - β_E * t) 0) ∧
      (∀ t : ℝ, r_E ≤ t →
        α_T - β_T * t < 0 ∧ α_D - β_D * t < 0 ∧ max (α_E - β_E * t) 0 = 0) := by
  dsimp only
  refine ⟨div_pos hαT hβT, hTD, hDE, by field_simp [hβT.ne', hβD.ne'], sub_pos.mpr hTD, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨by linarith [(div_lt_iff₀ hβT).mp ht.1], by linarith [(lt_div_iff₀ hβD).mp ht.2],
      lt_max_of_lt_left (by linarith [(lt_div_iff₀ hβE).mp (lt_trans ht.2 hDE)])⟩
  · intro t ht
    exact ⟨by linarith [(div_lt_iff₀ hβT).mp (lt_trans hTD ht.1)],
      by linarith [(div_lt_iff₀ hβD).mp ht.1],
      lt_max_of_lt_left (by linarith [(lt_div_iff₀ hβE).mp ht.2])⟩
  · intro t ht
    exact ⟨by linarith [(div_lt_iff₀ hβT).mp (lt_of_lt_of_le (lt_trans hTD hDE) ht)],
      by linarith [(div_lt_iff₀ hβD).mp (lt_of_lt_of_le hDE ht)],
      max_eq_right (by linarith [(div_le_iff₀ hβE).mp ht])⟩

/-- **Certified-No-Flip Silent-Failure Bridge (`ControlFlipLaw` `C100` × Silent-Proxy Interval):**
For ANY finite signed decision fan `f : ι → ℝ` on `s : Finset ι` with positive baseline margin
`fanMargin s f > 0`, relative perturbation trajectory `δ : ℝ → ι → ℝ` obeying
`AdmissibleRel s f (Λ * t) (δ t)` (`Λ > 0`), and truth trajectory `V_T : ℝ → ℝ` that turns
negative after `r_T < flipRadius s f / Λ`, EVERY point `t ∈ (r_T, flipRadius s f / Λ)` suffers
strict truth failure (`V_T t < 0`) strictly INSIDE `C100`'s certified no-flip corridor
(`0 < fanMargin s (fun i => f i + δ t i)`). -/
theorem controlFlipLaw_certified_silent_failure {ι : Type*}
    {s : Finset ι} {f : ι → ℝ} {δ : ℝ → ι → ℝ} {V_T : ℝ → ℝ} {Λ r_T : ℝ}
    (hM : 0 < fanMargin s f) (hΛ : 0 < Λ)
    (hadm : ∀ t : ℝ, 0 ≤ t → AdmissibleRel s f (Λ * t) (δ t))
    (hrT_nn : 0 ≤ r_T)
    (hrT_lt : r_T < flipRadius s f / Λ)
    (hV_neg : ∀ t : ℝ, r_T < t → V_T t < 0) :
    0 < flipRadius s f / Λ - r_T ∧
      ∀ t ∈ Set.Ioo r_T (flipRadius s f / Λ),
        V_T t < 0 ∧ 0 < fanMargin s (fun i => f i + δ t i) :=
  ⟨sub_pos.mpr hrT_lt, fun t ht =>
    ⟨hV_neg t ht.1, no_flip_of_lt_flipRadius hM (by linarith [(lt_div_iff₀ hΛ).mp ht.2])
      (hadm t (le_trans hrT_nn ht.1.le))⟩⟩

/-- Non-vacuity witness for Section 1: strict `Truth (2) < Decision (5/2) < Evaluator (4)`
ordering with Silent-Proxy Interval `(2, 5/2)` of width `1/2` and flat saturation for `t ≥ 4`. -/
theorem section1_nonvacuous_witness :
    ∃ α_T β_T α_D β_D α_E β_E : ℝ,
      0 < α_T ∧ 0 < β_T ∧ 0 < β_D ∧ 0 < β_E ∧
      α_T / β_T < α_D / β_D ∧ α_D / β_D < α_E / β_E ∧
      α_D / β_D - α_T / β_T = 1 / 2 := by
  refine ⟨1, 1 / 2, 5 / 2, 1, 2, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end BoundaryOrdering

end Relic.CatchSurfaceBoundaryOrder
