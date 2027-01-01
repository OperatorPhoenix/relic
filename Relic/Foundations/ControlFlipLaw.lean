import Mathlib
import VerificationKernel.Kernel.Decisions.ProjectedFan

/-!
# Sharp Fixed-Fan Adversarial Flip Law (`DP-2` / `C100` Control Package)

Machine-checked, `0 sorry` formalization of the exact fixed-fan condition law and sharp
coordinatewise-relative flip boundary in `tools/atlas_tools/control/{cancellation,delivery}.py`
(`fixed_fan_robustness`, `cancellation_pair`, `erase_family`):

1. **Exact Fan Mass & Condition Number Identities (`C100`):**
   - `posMass_sub_negMass`: `P - N = M`.
   - `posMass_add_negMass`: `P + N = G`.
   - `kappa_eq_two_classShare_sub_one`: `κ = G / M = 2 * CS - 1` (for every `M ≠ 0`).
   - `one_le_kappa`, `flipRadius_pos`, `flipRadius_le_one`, `kappa_eq_one_iff_nonneg`:
     `κ ≥ 1` and `r* = 1 / κ ∈ (0, 1]`, with `κ = 1 ↔ r* = 1 ↔ ∀ i ∈ s, 0 ≤ f i`.
2. **Sharp Coordinatewise-Relative No-Flip & Adversarial Flip Equivalence (`|δ_i| ≤ ε |f_i|`):**
   - `perturbed_margin_lower_bound`, `perturbed_margin_lower_bound_kappa`:
     every admissible perturbation satisfies `M * (1 - ε * κ) ≤ M'`.
   - `no_flip_of_lt_flipRadius`: sufficient bound — every `ε < r* = 1 / κ` strictly preserves `M' > 0`.
   - `boundary_adversary_hits_zero`: tightness at equality — `δ* = -r* |f|` is admissible and
     satisfies `M' = 0` identically.
   - `boundary_zero_unique_on_support`: uniqueness — `δ*` is the **unique** admissible perturbation
     on `s` achieving zero margin at `ε = r*`.
   - `adversary_flips_of_gt_flipRadius`: strict flip beyond boundary — for every `ε > r*`,
     `δ = -ε |f|` is admissible and satisfies `M' < 0`.
   - `sharp_no_flip_iff`, `sharp_nonneg_margin_iff`, `flipRadius_unimprovable`:
     complete necessary-and-sufficient characterizations proving `r* = 1 / κ` is unimprovable.
3. **Invariances & Balanced Cancellation-Injection Dynamics:**
   - `kappa_pos_scale`, `flipRadius_pos_scale`: invariance under positive fan rescaling `c > 0`.
   - `kappa_map_emb`, `flipRadius_map_emb`: invariance under fan reindexing/permutation.
   - `cancellation_injection_exact`: injecting a balanced `(+c, -c)` pair (`c > 0`) preserves
     `M` exactly while shifting `CS ↦ CS + c / M`, `κ ↦ κ + 2c / M`, and strictly shrinking `r*`.
4. **Fixed-Norm Delivery Pullback Erase Law (`delivery.py`):**
   - `eraseWrite_proj`, `eraseWrite_annihilates`, `eraseWrite_preserves_orth`: exact projection
     scaling by `(1 - u)`, complete annihilation at `u = 1`, and orthogonal invariance.

Extent: pure `NO DATA` / `law` (arbitrary finite contributor sets `s : Finset ι`, arbitrary real
contribution fans `f : ι → ℝ`, arbitrary real inner-product spaces `E`; zero stored weights or
empirical fixtures).
-/

namespace Relic.Foundations.ControlFlipLaw
open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw

open scoped BigOperators
open Finset

section FixedFan

variable {ι : Type*}

/-- Unit worst-case adversarial direction `-|f|`. -/
def adversarialDir (f : ι → ℝ) : ι → ℝ :=
  fun i => -|f i|

/-! ### 1. Exact Fan Mass & Condition Number Identities -/

theorem posMass_nonneg (s : Finset ι) (f : ι → ℝ) : 0 ≤ posMass s f :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem grossMass_nonneg (s : Finset ι) (f : ι → ℝ) : 0 ≤ grossMass s f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem one_le_classShare {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    1 ≤ classShare s f := by
  unfold classShare
  rw [one_le_div hM]
  linarith [posMass_sub_negMass s f, negMass_nonneg s f]

theorem one_le_kappa {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    1 ≤ kappa s f := by
  unfold kappa
  rw [one_le_div hM]
  exact fanMargin_le_grossMass s f

theorem flipRadius_le_one {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    flipRadius s f ≤ 1 := by
  rw [flipRadius_eq_margin_div_grossMass]
  exact (div_le_one (grossMass_pos_of_margin_pos hM)).mpr (fanMargin_le_grossMass s f)

/-- Zero cancellation characterization: `κ = 1` iff every fan contribution on `s` is nonnegative. -/
theorem kappa_eq_one_iff_nonneg {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    kappa s f = 1 ↔ ∀ i ∈ s, 0 ≤ f i := by
  unfold kappa
  rw [div_eq_one_iff_eq hM.ne']
  have hdiff : grossMass s f - fanMargin s f = 2 * negMass s f := by
    linarith [posMass_sub_negMass s f, posMass_add_negMass s f]
  constructor
  · intro heq i hi
    have hN : negMass s f = 0 := by linarith
    have hzero : max (-f i) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right (-f j) 0).mp hN i hi
    have hle : -f i ≤ 0 := by
      have := le_max_left (-f i) 0
      linarith
    linarith
  · intro hnn
    have hN : negMass s f = 0 := by
      unfold negMass
      exact Finset.sum_eq_zero fun i hi => max_eq_right (neg_nonpos.mpr (hnn i hi))
    linarith

/-- Equivalently, `r* = 1` iff there is zero cancellation (`∀ i ∈ s, 0 ≤ f i`). -/
theorem flipRadius_eq_one_iff_nonneg {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    flipRadius s f = 1 ↔ ∀ i ∈ s, 0 ≤ f i := by
  unfold flipRadius
  rw [inv_eq_one]
  exact kappa_eq_one_iff_nonneg hM

/-! ### 2. Perturbed Margin Envelope & Adversarial Direction -/

/-- Exact upper bound on the perturbed margin for every admissible perturbation. -/
theorem perturbed_margin_upper_bound {s : Finset ι} {f δ : ι → ℝ} {ε : ℝ}
    (hadm : AdmissibleRel s f ε δ) :
    fanMargin s (fun i => f i + δ i) ≤ fanMargin s f + ε * grossMass s f := by
  unfold fanMargin grossMass
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  apply add_le_add_right
  exact Finset.sum_le_sum fun i hi => le_of_abs_le (hadm i hi)

/-- Condition-number form of the exact perturbed-margin lower floor `M (1 - ε κ) ≤ M'`. -/
theorem perturbed_margin_lower_bound_kappa {s : Finset ι} {f δ : ι → ℝ} {ε : ℝ}
    (hM : fanMargin s f ≠ 0) (hadm : AdmissibleRel s f ε δ) :
    fanMargin s f * (1 - ε * kappa s f) ≤ fanMargin s (fun i => f i + δ i) := by
  have heq : fanMargin s f * (1 - ε * kappa s f) = fanMargin s f - ε * grossMass s f := by
    unfold kappa
    field_simp [hM]
  rw [heq]
  exact perturbed_margin_lower_bound hadm

/-- Condition-number form of the adversarial margin: `M' = M (1 - ε κ)`. -/
theorem adversarialPert_margin_eq_kappa {s : Finset ι} {f : ι → ℝ}
    (hM : fanMargin s f ≠ 0) (ε : ℝ) :
    fanMargin s (fun i => f i + adversarialPert f ε i) = fanMargin s f * (1 - ε * kappa s f) := by
  rw [adversarialPert_margin_eq]
  unfold kappa
  field_simp [hM]

/-- Exact uniqueness of the worst-case lower-bound attainer on `s`: an admissible `δ` hits
`M - ε G` iff `δ_i = -ε |f_i|` on every coordinate `i ∈ s`. -/
theorem perturbed_margin_eq_lower_iff {s : Finset ι} {f δ : ι → ℝ} {ε : ℝ}
    (hadm : AdmissibleRel s f ε δ) :
    fanMargin s (fun i => f i + δ i) = fanMargin s f - ε * grossMass s f ↔
      ∀ i ∈ s, δ i = adversarialPert f ε i := by
  unfold fanMargin grossMass adversarialPert
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hiff :
      (∑ i ∈ s, f i) + (∑ i ∈ s, δ i) = (∑ i ∈ s, f i) - ∑ i ∈ s, ε * |f i| ↔
        ∑ i ∈ s, (δ i + ε * |f i|) = 0 := by
    rw [Finset.sum_add_distrib]
    constructor <;> intro h <;> linarith
  rw [hiff]
  have hnn : ∀ i ∈ s, 0 ≤ δ i + ε * |f i| := by
    intro i hi
    linarith [neg_le_of_abs_le (hadm i hi)]
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i hi; linarith [h i hi]
  · intro h i hi; linarith [h i hi]

/-! ### 3. Sharp Fixed-Fan No-Flip & Adversarial Flip Laws -/

/-- **Exact boundary attainment (`ε = r*`):** the explicit adversarial perturbation
`δ* = -r* |f|` is admissible at `r* = 1 / κ` and hits exact zero margin `M' = 0`. -/
theorem boundary_adversary_hits_zero {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    AdmissibleRel s f (flipRadius s f) (adversarialPert f (flipRadius s f)) ∧
      fanMargin s (fun i => f i + adversarialPert f (flipRadius s f) i) = 0 := by
  have hG : 0 < grossMass s f := grossMass_pos_of_margin_pos hM
  have hr : 0 ≤ flipRadius s f := (flipRadius_pos hM).le
  refine ⟨adversarialPert_admissible s f hr, ?_⟩
  rw [adversarialPert_margin_eq, flipRadius_eq_margin_div_grossMass]
  field_simp [hG.ne']
  ring

/-- **Uniqueness of the boundary zero:** at `ε = r*`, `δ* = -r* |f|` is the unique admissible
perturbation on `s` that drives the margin to zero. -/
theorem boundary_zero_unique_on_support {s : Finset ι} {f δ : ι → ℝ}
    (hM : 0 < fanMargin s f) (hadm : AdmissibleRel s f (flipRadius s f) δ) :
    fanMargin s (fun i => f i + δ i) = 0 ↔
      ∀ i ∈ s, δ i = adversarialPert f (flipRadius s f) i := by
  have hG : 0 < grossMass s f := grossMass_pos_of_margin_pos hM
  have hzero : fanMargin s f - flipRadius s f * grossMass s f = 0 := by
    rw [flipRadius_eq_margin_div_grossMass]
    field_simp [hG.ne']
    ring
  rw [← hzero]
  exact perturbed_margin_eq_lower_iff hadm

/-- **Strict flip above the boundary (`ε > r*`):** for every `ε > 1 / κ`, the adversarial
perturbation `δ = -ε |f|` is admissible and strictly flips the margin negative (`M' < 0`). -/
theorem adversary_flips_of_gt_flipRadius {s : Finset ι} {f : ι → ℝ} {ε : ℝ}
    (hM : 0 < fanMargin s f) (hgt : flipRadius s f < ε) :
    AdmissibleRel s f ε (adversarialPert f ε) ∧
      fanMargin s (fun i => f i + adversarialPert f ε i) < 0 := by
  have hG : 0 < grossMass s f := grossMass_pos_of_margin_pos hM
  have hε : 0 ≤ ε := le_trans (flipRadius_pos hM).le hgt.le
  refine ⟨adversarialPert_admissible s f hε, ?_⟩
  rw [adversarialPert_margin_eq]
  rw [flipRadius_eq_margin_div_grossMass, div_lt_iff₀ hG] at hgt
  linarith

/-- **Sharp non-flipping closed-ball characterization (`↔`):** every admissible perturbation at
radius `ε ≥ 0` keeps `M' ≥ 0` iff `ε ≤ 1 / κ`. -/
theorem sharp_nonneg_margin_iff {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ δ : ι → ℝ, AdmissibleRel s f ε δ → 0 ≤ fanMargin s (fun i => f i + δ i)) ↔
      ε ≤ flipRadius s f := by
  constructor
  · intro hall
    have hnn := hall (adversarialPert f ε) (adversarialPert_admissible s f hε)
    rw [adversarialPert_margin_eq] at hnn
    rw [flipRadius_eq_margin_div_grossMass, le_div_iff₀ (grossMass_pos_of_margin_pos hM)]
    linarith
  · intro hle δ hadm
    exact nonneg_margin_of_le_flipRadius hM hle hadm

/-- **Unimprovability of `r* = 1 / κ`:** no strictly larger threshold `R > r*` can certify
sign preservation over the coordinatewise-relative perturbation class. -/
theorem flipRadius_unimprovable {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) {R : ℝ}
    (hR : ∀ ε : ℝ, 0 ≤ ε → ε < R →
      ∀ δ : ι → ℝ, AdmissibleRel s f ε δ → 0 < fanMargin s (fun i => f i + δ i)) :
    R ≤ flipRadius s f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hadm, hzero⟩ := boundary_adversary_hits_zero hM
  have hpos := hR (flipRadius s f) (flipRadius_pos hM).le hlt
    (adversarialPert f (flipRadius s f)) hadm
  linarith

/-! ### 4. Scale Invariance, Reindexing Invariance & Cancellation-Injection Dynamics -/

theorem fanMargin_scale (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    fanMargin s (fun i => c * f i) = c * fanMargin s f := by
  unfold fanMargin
  rw [← Finset.mul_sum]

theorem posMass_pos_scale (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    posMass s (fun i => c * f i) = c * posMass s f := by
  unfold posMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_max_of_nonneg _ _ hc, mul_zero]

theorem grossMass_pos_scale (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    grossMass s (fun i => c * f i) = c * grossMass s f := by
  unfold grossMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg hc]

/-- Positive rescaling invariance of `CS`, `κ`, and `r*`. -/
theorem classShare_pos_scale (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    classShare s (fun i => c * f i) = classShare s f := by
  unfold classShare
  rw [posMass_pos_scale s f hc.le, fanMargin_scale, mul_div_mul_left _ _ hc.ne']

theorem kappa_pos_scale (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    kappa s (fun i => c * f i) = kappa s f := by
  unfold kappa
  rw [grossMass_pos_scale s f hc.le, fanMargin_scale, mul_div_mul_left _ _ hc.ne']

theorem flipRadius_pos_scale (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    flipRadius s (fun i => c * f i) = flipRadius s f := by
  unfold flipRadius
  rw [kappa_pos_scale s f hc]

/-- Permutation / reindexing invariance of `κ` and `r*`. -/
theorem kappa_map_emb {ι' : Type*} (s : Finset ι') (e : ι' ↪ ι) (f : ι → ℝ) :
    kappa (s.map e) f = kappa s (f ∘ e) := by
  unfold kappa grossMass fanMargin
  simp only [Finset.sum_map, Function.comp_apply]

theorem flipRadius_map_emb {ι' : Type*} (s : Finset ι') (e : ι' ↪ ι) (f : ι → ℝ) :
    flipRadius (s.map e) f = flipRadius s (f ∘ e) := by
  unfold flipRadius
  rw [kappa_map_emb]

/-- **Balanced cancellation-injection law (`cancellation_pair`):**
injecting two fresh opposing carriers `a, b ∉ s` (`a ≠ b`) with exact balanced contributions
`+c` and `-c` (`c > 0`) preserves the parent margin `M` identically while shifting `P ↦ P + c`,
`G ↦ G + 2c`, `CS ↦ CS + c / M`, `κ ↦ κ + 2c / M`, and strictly shrinking the sharp no-flip
radius `r*`. -/
theorem cancellation_injection_exact [DecidableEq ι]
    {s : Finset ι} {f g : ι → ℝ} {a b : ι} {c : ℝ}
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (hc : 0 < c)
    (hM : 0 < fanMargin s f)
    (hga : g a = c) (hgb : g b = -c) (hgs : ∀ i ∈ s, g i = f i) :
    let s' := insert a (insert b s)
    fanMargin s' g = fanMargin s f ∧
    posMass s' g = posMass s f + c ∧
    grossMass s' g = grossMass s f + 2 * c ∧
    classShare s' g = classShare s f + c / fanMargin s f ∧
    kappa s' g = kappa s f + 2 * c / fanMargin s f ∧
    flipRadius s' g < flipRadius s f := by
  intro s'
  have ha_ins : a ∉ insert b s := by
    simp [Finset.mem_insert, hab, ha]
  have hmargin : fanMargin s' g = fanMargin s f := by
    unfold fanMargin
    change ∑ i ∈ insert a (insert b s), g i = ∑ i ∈ s, f i
    rw [Finset.sum_insert ha_ins, Finset.sum_insert hb, hga, hgb,
      Finset.sum_congr rfl fun i hi => hgs i hi]
    ring
  have hpos : posMass s' g = posMass s f + c := by
    unfold posMass
    change ∑ i ∈ insert a (insert b s), max (g i) 0 = (∑ i ∈ s, max (f i) 0) + c
    rw [Finset.sum_insert ha_ins, Finset.sum_insert hb, hga, hgb,
      Finset.sum_congr rfl fun i hi => by rw [hgs i hi],
      max_eq_left hc.le, max_eq_right (neg_nonpos.mpr hc.le)]
    ring
  have hgross : grossMass s' g = grossMass s f + 2 * c := by
    unfold grossMass
    change ∑ i ∈ insert a (insert b s), |g i| = (∑ i ∈ s, |f i|) + 2 * c
    rw [Finset.sum_insert ha_ins, Finset.sum_insert hb, hga, hgb,
      Finset.sum_congr rfl fun i hi => by rw [hgs i hi],
      abs_of_pos hc, abs_neg, abs_of_pos hc]
    ring
  have hcs : classShare s' g = classShare s f + c / fanMargin s f := by
    unfold classShare
    rw [hmargin, hpos, add_div]
  have hkap : kappa s' g = kappa s f + 2 * c / fanMargin s f := by
    unfold kappa
    rw [hmargin, hgross, add_div]
  have hrad : flipRadius s' g < flipRadius s f := by
    rw [flipRadius_eq_margin_div_grossMass, flipRadius_eq_margin_div_grossMass, hmargin, hgross]
    have hG : 0 < grossMass s f := grossMass_pos_of_margin_pos hM
    exact div_lt_div_of_pos_left hM hG (by linarith)
  exact ⟨hmargin, hpos, hgross, hcs, hkap, hrad⟩

end FixedFan

section DeliveryErase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fixed-norm delivery erase family (`delivery.py:erase_family`):
`w'(u) = w - u * ⟨rhat, w⟩ • rhat`. -/
noncomputable def eraseWrite (w rhat : E) (u : ℝ) : E :=
  w - (u * inner ℝ rhat w) • rhat

/-- Along the unit delivery pullback `rhat`, erasing by fraction `u` scales the delivered
projection by `1 - u`. -/
theorem eraseWrite_proj (w rhat : E) (u : ℝ) (hr : ‖rhat‖ = 1) :
    inner ℝ rhat (eraseWrite w rhat u) = (1 - u) * inner ℝ rhat w := by
  unfold eraseWrite
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hr]
  ring

/-- Full erase (`u = 1`) completely annihilates the delivered margin projection. -/
theorem eraseWrite_annihilates (w rhat : E) (hr : ‖rhat‖ = 1) :
    inner ℝ rhat (eraseWrite w rhat 1) = 0 := by
  rw [eraseWrite_proj w rhat 1 hr]
  ring

/-- Every `rhat`-orthogonal component of the write row is left identically untouched by `eraseWrite`. -/
theorem eraseWrite_preserves_orth (w rhat v : E) (u : ℝ) (hv : inner ℝ rhat v = 0) :
    inner ℝ v (eraseWrite w rhat u) = inner ℝ v w := by
  unfold eraseWrite
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm rhat v, hv, mul_zero, sub_zero]

end DeliveryErase

end Relic.Foundations.ControlFlipLaw
