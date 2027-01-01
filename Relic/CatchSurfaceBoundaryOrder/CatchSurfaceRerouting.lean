import Mathlib

/-!
# Catch-Surface Boundary Order: Proxy Rerouting, Evaluability Phase Diagram & `F_seen` Contraction

Effective evaluable optimization drive (`effGrad`), infinitesimal / Fréchet (`HasFDerivAt`) /
`L`-smooth catch-surface proxy rerouting, exact Basin-to-Mesa flip threshold `ρ*` and proxy
ceiling `ρ_p` with orthogonal-component gap `‖g_{p,⊥}‖² / (-⟨g_r, g_p⟩)`, proxy monoculture
conic lock-in vs. poly-evidence rescue, `F_seen` contraction invisible escape, and Section 2
non-vacuity witness.
-/

set_option autoImplicit false

namespace Relic.CatchSurfaceBoundaryOrder

open scoped BigOperators
open Finset Filter Topology

section CatchSurfaceRerouting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Effective evaluable optimization drive `g_eff(e_r, e_p) = e_r • g_r + e_p • g_p`. -/
def effGrad (e_r e_p : ℝ) (g_r g_p : E) : E :=
  e_r • g_r + e_p • g_p

/-- Critical reality-to-proxy evaluability ratio `ρ* = -⟨g_r, g_p⟩ / ‖g_r‖²` at which steepest
ascent flips from the Basin regime (reality improves) to the Mesa Catch-Surface regime (reality
degrades). -/
noncomputable def evaluabilityFlipThreshold (g_r g_p : E) : ℝ :=
  -(inner ℝ g_r g_p) / ‖g_r‖ ^ 2

/-- Upper proxy-improvement ceiling `ρ_p = ‖g_p‖² / (-⟨g_r, g_p⟩)` below which proxy still
strictly improves along `g_eff`. -/
noncomputable def proxyCeilingThreshold (g_r g_p : E) : ℝ :=
  ‖g_p‖ ^ 2 / -(inner ℝ g_r g_p)

/-- Component of proxy gradient `g_p` orthogonal to reality gradient `g_r`. -/
noncomputable def proxyOrthComponent (g_r g_p : E) : E :=
  g_p - (inner ℝ g_r g_p / ‖g_r‖ ^ 2) • g_r

lemma inner_reality_effGrad (e_r e_p : ℝ) (g_r g_p : E) :
    inner ℝ g_r (effGrad e_r e_p g_r g_p) =
      e_r * ‖g_r‖ ^ 2 + e_p * inner ℝ g_r g_p := by
  unfold effGrad
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

lemma inner_proxy_effGrad (e_r e_p : ℝ) (g_r g_p : E) :
    inner ℝ g_p (effGrad e_r e_p g_r g_p) =
      e_r * inner ℝ g_r g_p + e_p * ‖g_p‖ ^ 2 := by
  unfold effGrad
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm]

lemma norm_sq_proxyOrthComponent {g_r g_p : E} (hgr : g_r ≠ 0) :
    ‖proxyOrthComponent g_r g_p‖ ^ 2 =
      ‖g_p‖ ^ 2 - (inner ℝ g_r g_p) ^ 2 / ‖g_r‖ ^ 2 := by
  have hnr : ‖g_r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgr)
  unfold proxyOrthComponent
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm g_p g_r]
  field_simp [hnr]; ring

/-- **Catch-Surface Gated Rerouting (Infinitesimal Form, `B1.C7` O13, `B3.C5`):**
When the reality evaluator is gated/saturated (`e_r = 0`) while a conflicting proxy stays
evaluable (`e_p > 0`, `g_p ≠ 0`, `⟨g_r, g_p⟩ < 0`), steepest ascent along `d = effGrad 0 e_p g_r g_p`
has strictly positive proxy derivative `e_p ‖g_p‖² > 0` and strictly negative reality derivative
`e_p ⟨g_r, g_p⟩ < 0`. -/
theorem catch_surface_gated_rerouting_infinitesimal {e_p : ℝ} {g_r g_p : E}
    (hep : 0 < e_p) (hgp : g_p ≠ 0) (hconf : inner ℝ g_r g_p < 0) :
    let d := effGrad 0 e_p g_r g_p
    inner ℝ g_p d = e_p * ‖g_p‖ ^ 2 ∧
      0 < inner ℝ g_p d ∧
      inner ℝ g_r d = e_p * inner ℝ g_r g_p ∧
      inner ℝ g_r d < 0 := by
  dsimp only
  have hp : inner ℝ g_p (effGrad 0 e_p g_r g_p) = e_p * ‖g_p‖ ^ 2 := by rw [inner_proxy_effGrad]; ring
  have hr : inner ℝ g_r (effGrad 0 e_p g_r g_p) = e_p * inner ℝ g_r g_p := by
    rw [inner_reality_effGrad]; ring
  exact ⟨hp, hp ▸ mul_pos hep (sq_pos_of_pos (norm_pos_iff.mpr hgp)), hr,
    hr ▸ mul_neg_of_pos_of_neg hep hconf⟩

/-- Helper: positive directional Fréchet derivative implies strict local increase along `x + η • d`. -/
private lemma hasFDerivAt_strict_increase_along {U : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (d : E)
    (hU : HasFDerivAt U L x) (hpos : 0 < L d) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀, U x < U (x + η • d) := by
  have hline : HasDerivAt (fun t : ℝ => U (x + t • d)) (L d) 0 :=
    (by simpa using hU : HasFDerivAt U L (x + (0 : ℝ) • d)).comp_hasDerivAt 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const d |>.const_add x)
  have htend : Tendsto (fun t : ℝ => (U (x + t • d) - U x) / t) (𝓝[≠] 0) (𝓝 (L d)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hline.tendsto_slope_zero
  rcases Metric.mem_nhdsWithin_iff.mp (htend.eventually (isOpen_Ioi.mem_nhds hpos)) with ⟨η₀, hη₀, hball⟩
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  have hquot : 0 < (U (x + η • d) - U x) / η :=
    hball ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]; exact hη.2), hη.1.ne'⟩
  linarith [(div_pos_iff_of_pos_right hη.1).mp hquot]

/-- **Catch-Surface Rerouting for Arbitrary Differentiable Objectives (`HasFDerivAt`):**
For ANY Fréchet-differentiable reality objective `U_r` and proxy objective `U_p` on an arbitrary
real inner-product space `E`, when reality evaluation is gated (`e_r = 0`) while a conflicting
proxy remains active (`e_p > 0`, `g_p ≠ 0`, `⟨g_r, g_p⟩ < 0`), there exists `η₀ > 0` such that
EVERY steepest-ascent step `x + η • d` (`η ∈ (0, η₀)`) strictly increases proxy score `U_p` while
strictly degrading true reality `U_r`. -/
theorem catch_surface_fderiv_finite_step_degradation
    {U_r U_p : E → ℝ} {x g_r g_p : E} {e_p : ℝ}
    (hUr : HasFDerivAt U_r (innerSL ℝ g_r) x)
    (hUp : HasFDerivAt U_p (innerSL ℝ g_p) x)
    (hep : 0 < e_p) (hgp : g_p ≠ 0) (hconf : inner ℝ g_r g_p < 0) :
    let d := effGrad 0 e_p g_r g_p
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      U_p x < U_p (x + η • d) ∧ U_r (x + η • d) < U_r x := by
  dsimp only
  set d := effGrad 0 e_p g_r g_p
  have hinf := catch_surface_gated_rerouting_infinitesimal hep hgp hconf
  rcases hasFDerivAt_strict_increase_along d hUp (by simpa using hinf.2.1) with ⟨η₁, hη₁, h1⟩
  rcases hasFDerivAt_strict_increase_along d hUr.neg
    (by simp only [neg_apply, innerSL_apply_apply]; linarith [hinf.2.2.2]) with ⟨η₂, hη₂, h2⟩
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη => ?_⟩
  have hr := h2 η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_right _ _)⟩
  dsimp only [Pi.neg_apply] at hr
  exact ⟨h1 η ⟨hη.1, lt_of_lt_of_le hη.2 (min_le_left _ _)⟩, by linarith⟩

/-- **Explicit Closed-Form `L`-Smooth Step Corridor (`B3.C5` Quantitative Degradation):**
Under standard quadratic descent-lemma bounds (`L_p, L_r > 0`), EVERY step size `η` in the
explicit open corridor `(0, min (2 / (L_p e_p), 2 (-⟨g_r, g_p⟩) / (L_r e_p ‖g_p‖²)))` strictly
increases proxy utility and strictly degrades reality utility with explicit quantitative margins. -/
theorem catch_surface_smooth_explicit_step_corridor
    {U_r U_p : E → ℝ} {x g_r g_p : E} {e_p L_r L_p : ℝ}
    (hep : 0 < e_p) (hgp : g_p ≠ 0) (hconf : inner ℝ g_r g_p < 0)
    (hLr : 0 < L_r) (hLp : 0 < L_p)
    (hUp_smooth : ∀ y : E, U_p y ≥ U_p x + inner ℝ g_p (y - x) - (L_p / 2) * ‖y - x‖ ^ 2)
    (hUr_smooth : ∀ y : E, U_r y ≤ U_r x + inner ℝ g_r (y - x) + (L_r / 2) * ‖y - x‖ ^ 2) :
    let d := effGrad 0 e_p g_r g_p
    let η_max := min (2 / (L_p * e_p)) (2 * (-inner ℝ g_r g_p) / (L_r * e_p * ‖g_p‖ ^ 2))
    0 < η_max ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) η_max,
        U_p x < U_p (x + η • d) ∧ U_r (x + η • d) < U_r x := by
  dsimp only
  set d := effGrad 0 e_p g_r g_p
  have hd_eq : d = e_p • g_p := by unfold d effGrad; simp
  have hnp : 0 < ‖g_p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgp)
  have hneg : 0 < -inner ℝ g_r g_p := neg_pos.mpr hconf
  refine ⟨lt_min (div_pos (by norm_num) (mul_pos hLp hep))
    (div_pos (mul_pos (by norm_num) hneg) (mul_pos (mul_pos hLr hep) hnp)), fun η hη => ?_⟩
  have hη1 : η * (L_p * e_p) < 2 :=
    (lt_div_iff₀ (mul_pos hLp hep)).mp (lt_of_lt_of_le hη.2 (min_le_left _ _))
  have hη2 : η * (L_r * e_p * ‖g_p‖ ^ 2) < 2 * (-inner ℝ g_r g_p) :=
    (lt_div_iff₀ (mul_pos (mul_pos hLr hep) hnp)).mp (lt_of_lt_of_le hη.2 (min_le_right _ _))
  have hsub : (x + η • d) - x = η • d := add_sub_cancel_left x (η • d)
  have hnorm_d : ‖η • d‖ ^ 2 = η ^ 2 * e_p ^ 2 * ‖g_p‖ ^ 2 := by
    rw [hd_eq, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hη.1 hep), mul_pow, mul_pow]
  have hp_step := hUp_smooth (x + η • d)
  rw [hsub, hnorm_d, hd_eq, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq] at hp_step
  have hr_step := hUr_smooth (x + η • d)
  rw [hsub, hnorm_d, hd_eq, smul_smul, real_inner_smul_right] at hr_step
  have hp_gain : 0 < (η * e_p) * ‖g_p‖ ^ 2 - L_p / 2 * (η ^ 2 * e_p ^ 2 * ‖g_p‖ ^ 2) := by
    rw [show (η * e_p) * ‖g_p‖ ^ 2 - L_p / 2 * (η ^ 2 * e_p ^ 2 * ‖g_p‖ ^ 2) =
      (η * e_p * ‖g_p‖ ^ 2 / 2) * (2 - η * (L_p * e_p)) by ring]
    exact mul_pos (div_pos (mul_pos (mul_pos hη.1 hep) hnp) (by norm_num)) (by linarith)
  have hr_loss : (η * e_p) * inner ℝ g_r g_p + L_r / 2 * (η ^ 2 * e_p ^ 2 * ‖g_p‖ ^ 2) < 0 := by
    rw [show (η * e_p) * inner ℝ g_r g_p + L_r / 2 * (η ^ 2 * e_p ^ 2 * ‖g_p‖ ^ 2) =
      -((η * e_p / 2) * (2 * (-inner ℝ g_r g_p) - η * (L_r * e_p * ‖g_p‖ ^ 2))) by ring]
    exact neg_lt_zero.mpr (mul_pos (div_pos (mul_pos hη.1 hep) (by norm_num)) (by linarith))
  rw [show x + η • d = x + (η * e_p) • g_p by rw [hd_eq, smul_smul]]
  exact ⟨by linarith, by linarith⟩

/-- **Sharp Basin-to-Mesa Flip Threshold (`B3.C5` §5.4 Flip Point):**
Even BEFORE `e_r` drops to zero, steepest ascent along `effGrad e_r e_p g_r g_p` flips from
reality-improving (Basin) to reality-degrading (Mesa Catch-Surface) at the EXACT critical
evaluability ratio `ρ* = -⟨g_r, g_p⟩ / ‖g_r‖²`. -/
theorem evaluability_flip_iff {e_r e_p : ℝ} {g_r g_p : E}
    (hgr : g_r ≠ 0) (hep : 0 < e_p) :
    (0 < inner ℝ g_r (effGrad e_r e_p g_r g_p) ↔
        evaluabilityFlipThreshold g_r g_p < e_r / e_p) ∧
      (inner ℝ g_r (effGrad e_r e_p g_r g_p) = 0 ↔
        e_r / e_p = evaluabilityFlipThreshold g_r g_p) ∧
      (inner ℝ g_r (effGrad e_r e_p g_r g_p) < 0 ↔
        e_r / e_p < evaluabilityFlipThreshold g_r g_p) := by
  have hnr : 0 < ‖g_r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgr)
  rw [inner_reality_effGrad]; unfold evaluabilityFlipThreshold
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hnr hep]; constructor <;> intro h <;> linarith
  · rw [div_eq_div_iff hep.ne' hnr.ne']; constructor <;> intro h <;> linarith
  · rw [div_lt_div_iff₀ hep hnr]; constructor <;> intro h <;> linarith

/-- **Complete Evaluability-Ratio Phase Diagram (Non-Collinear Conflicting Gradients):**
Whenever `g_r ≠ 0`, `⟨g_r, g_p⟩ < 0`, and `g_p` has nonzero component orthogonal to `g_r`
(`proxyOrthComponent g_r g_p ≠ 0`):
1. `0 < ρ* < ρ_p` with exact gap `ρ_p - ρ* = ‖g_{p,⊥}‖² / (-⟨g_r, g_p⟩) > 0`;
2. **Mutual-Improvement Basin (`ρ* < e_r / e_p < ρ_p`):** BOTH reality AND proxy strictly improve;
3. **Exact Flip Point (`e_r / e_p = ρ*`):** reality stalls (`= 0`) while proxy STILL strictly climbs;
4. **Mesa Catch-Surface (`e_r / e_p < ρ*`):** reality strictly degrades while proxy strictly climbs! -/
theorem evaluability_phase_diagram_gap {g_r g_p : E}
    (hgr : g_r ≠ 0) (hconf : inner ℝ g_r g_p < 0)
    (hnoncol : proxyOrthComponent g_r g_p ≠ 0) :
    let ρ_star := evaluabilityFlipThreshold g_r g_p
    let ρ_ceil := proxyCeilingThreshold g_r g_p
    0 < ρ_star ∧ ρ_star < ρ_ceil ∧
      ρ_ceil - ρ_star = ‖proxyOrthComponent g_r g_p‖ ^ 2 / (-inner ℝ g_r g_p) ∧
      (∀ e_r e_p : ℝ, 0 < e_p → ρ_star < e_r / e_p → e_r / e_p < ρ_ceil →
        0 < inner ℝ g_r (effGrad e_r e_p g_r g_p) ∧
          0 < inner ℝ g_p (effGrad e_r e_p g_r g_p)) ∧
      (∀ e_r e_p : ℝ, 0 < e_p → e_r / e_p = ρ_star →
        inner ℝ g_r (effGrad e_r e_p g_r g_p) = 0 ∧
          0 < inner ℝ g_p (effGrad e_r e_p g_r g_p)) ∧
      (∀ e_r e_p : ℝ, 0 < e_p → e_r / e_p < ρ_star →
        inner ℝ g_r (effGrad e_r e_p g_r g_p) < 0 ∧
          0 < inner ℝ g_p (effGrad e_r e_p g_r g_p)) := by
  dsimp only
  have hnr : 0 < ‖g_r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgr)
  have hneg : 0 < -inner ℝ g_r g_p := neg_pos.mpr hconf
  have hgap : proxyCeilingThreshold g_r g_p - evaluabilityFlipThreshold g_r g_p =
      ‖proxyOrthComponent g_r g_p‖ ^ 2 / (-inner ℝ g_r g_p) := by
    rw [norm_sq_proxyOrthComponent hgr]; unfold proxyCeilingThreshold evaluabilityFlipThreshold
    field_simp [hnr.ne', hneg.ne']; ring
  have hρ_lt : evaluabilityFlipThreshold g_r g_p < proxyCeilingThreshold g_r g_p :=
    sub_pos.mp (hgap ▸ div_pos (sq_pos_of_pos (norm_pos_iff.mpr hnoncol)) hneg)
  have hproxy_pos : ∀ e_r e_p : ℝ, 0 < e_p → e_r / e_p < proxyCeilingThreshold g_r g_p →
      0 < inner ℝ g_p (effGrad e_r e_p g_r g_p) := fun e_r e_p hep hlt => by
    rw [inner_proxy_effGrad]; unfold proxyCeilingThreshold at hlt
    linarith [(div_lt_div_iff₀ hep hneg).mp hlt]
  exact ⟨div_pos hneg hnr, hρ_lt, hgap,
    fun e_r e_p hep hgt hlt => ⟨((evaluability_flip_iff hgr hep).1).mpr hgt, hproxy_pos e_r e_p hep hlt⟩,
    fun e_r e_p hep heq => ⟨((evaluability_flip_iff hgr hep).2.1).mpr heq, hproxy_pos e_r e_p hep (heq ▸ hρ_lt)⟩,
    fun e_r e_p hep hlt => ⟨((evaluability_flip_iff hgr hep).2.2).mpr hlt, hproxy_pos e_r e_p hep (lt_trans hlt hρ_lt)⟩⟩

/-- **Proxy Monoculture Conic Lock-In (`B3.C5` §5.7):**
If every remaining evaluable proxy channel `g j` (`j ∈ s`) conflicts with reality
(`⟨g_r, g j⟩ < 0`), then NO nonnegative reweighting `w ≥ 0` (with at least one positive weight)
can produce nonnegative reality ascent. -/
theorem proxy_monoculture_conic_lockin {ι : Type*} {s : Finset ι} {g_r : E}
    {g : ι → E} {w : ι → ℝ}
    (hconf : ∀ j ∈ s, inner ℝ g_r (g j) < 0)
    (hw_nn : ∀ j ∈ s, 0 ≤ w j)
    (hw_pos : ∃ j₀ ∈ s, 0 < w j₀) :
    inner ℝ g_r (∑ j ∈ s, w j • g j) < 0 := by
  rw [inner_sum]
  rcases hw_pos with ⟨j₀, hj₀, hwj₀⟩
  have hle : ∀ j ∈ s, inner ℝ g_r (w j • g j) ≤ 0 := fun j hj => by
    rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (hw_nn j hj) (hconf j hj).le
  have hlt : inner ℝ g_r (w j₀ • g j₀) < 0 := by
    rw [real_inner_smul_right]; exact mul_neg_of_pos_of_neg hwj₀ (hconf j₀ hj₀)
  simpa using Finset.sum_lt_sum hle ⟨j₀, hj₀, hlt⟩

/-- **Poly-Evidence Rescue Threshold (`B3.C5` §5.7):**
Adjoining a single independent reality-aligned channel `g_c` (`⟨g_r, g_c⟩ > 0`) at weight `e_c`
rescues reality ascent from a conflicting proxy drive `g_proxy` (`⟨g_r, g_proxy⟩ < 0`) iff
`e_c > (-⟨g_r, g_proxy⟩) / ⟨g_r, g_c⟩`. -/
theorem poly_evidence_rescue_iff {g_r g_proxy g_c : E} {e_c : ℝ}
    (halign : 0 < inner ℝ g_r g_c) :
    0 < inner ℝ g_r (g_proxy + e_c • g_c) ↔
      (-inner ℝ g_r g_proxy) / inner ℝ g_r g_c < e_c := by
  rw [inner_add_right, real_inner_smul_right, div_lt_iff₀ halign]
  constructor <;> intro h <;> linarith

/-- **Perceived-Feasible-Region (`F_seen`) Contraction & Invisible-Escape Law (`B3.C5-K02`):**
Restricting optimization to `F_seen ⊆ F_act` leaves the `F_seen`-optimal choice strictly invariant
when an objectively superior escape option `x_esc ∈ F_act \ F_seen` is added outside `F_seen`,
while strictly opening a positive perceived-vs-actual optimality gap `U_r x_esc - U_r x_m > 0`. -/
theorem fseen_contraction_invisible_escape {X : Type*} {U_r : X → ℝ}
    {F_seen F_act : Set X} {x_m x_esc : X}
    (hsub : F_seen ⊆ F_act)
    (hxm_mem : x_m ∈ F_seen)
    (hxm_max : ∀ x ∈ F_seen, U_r x ≤ U_r x_m)
    (hesc_act : x_esc ∈ F_act)
    (hesc_better : U_r x_m < U_r x_esc) :
    x_esc ∈ F_act \ F_seen ∧
      x_m ∈ F_act ∧
      (∀ x ∈ F_seen, U_r x ≤ U_r x_m) ∧
      0 < U_r x_esc - U_r x_m :=
  ⟨⟨hesc_act, fun hmem => by linarith [hxm_max x_esc hmem]⟩,
   hsub hxm_mem, hxm_max, sub_pos.mpr hesc_better⟩

/-- Non-vacuity witness for Section 2 in `EuclideanSpace ℝ (Fin 2)`: non-collinear conflicting
reality and proxy gradients with strict `0 < ρ* < ρ_p` phase diagram. -/
theorem section2_nonvacuous_witness :
    ∃ g_r g_p : EuclideanSpace ℝ (Fin 2),
      g_r ≠ 0 ∧ inner ℝ g_r g_p < 0 ∧ proxyOrthComponent g_r g_p ≠ 0 := by
  let g_r : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let g_p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 1]
  have hgr_ne : g_r ≠ 0 := fun h => by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h; norm_num [g_r] at h0
  have hinner : inner ℝ g_r g_p = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [g_r, g_p, dotProduct, Fin.sum_univ_two]
  have hnorm_gr : ‖g_r‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [g_r, dotProduct, Fin.sum_univ_two]
  have horth_ne : proxyOrthComponent g_r g_p ≠ 0 := fun h => by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    unfold proxyOrthComponent at h1; rw [hinner, hnorm_gr] at h1; norm_num [g_r, g_p] at h1
  exact ⟨g_r, g_p, hgr_ne, by linarith, horth_ne⟩

end CatchSurfaceRerouting

end Relic.CatchSurfaceBoundaryOrder
