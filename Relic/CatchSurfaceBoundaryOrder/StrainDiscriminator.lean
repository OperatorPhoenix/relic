import Mathlib

/-!
# Catch-Surface Boundary Order: Care-vs-Control Autonomous-Divergence Strain Discriminator

Hilbert-space Care-First vs. Control-First/Steel quadratic policy objectives and unique global
minimizers (`carePolicy_unique_minimizer`, `ctrlPolicy_unique_minimizer`), zero-strain pooling
indistinguishability, strict autonomous-divergence separation, threshold-delayed Steel blindness
vs. supra-threshold slope-flip separation, authority-ceiling strain-landing separation, and
Section 3 non-vacuity witness.
-/

set_option autoImplicit false

namespace Relic.CatchSurfaceBoundaryOrder

section StrainDiscriminator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Care-First policy objective at autonomous-divergence strain `s`: jointly balances baseline
effort around `b₀` (`α > 0`) and support for the recipient's autonomous shift `b₀ + s • v` (`β > 0`). -/
noncomputable def careObj (α β : ℝ) (b₀ v : E) (s : ℝ) (u : E) : ℝ :=
  (α / 2) * ‖u - b₀‖ ^ 2 + (β / 2) * ‖u - (b₀ + s • v)‖ ^ 2

/-- Control-First / Steel (CSH) policy objective at strain `s`: matches baseline support `b₀`,
but counters autonomous divergence along `v` toward `b₀ - (κ s) • v` (`κ ≥ 0`, `γ > 0`). -/
noncomputable def ctrlObj (α γ κ : ℝ) (b₀ v : E) (s : ℝ) (u : E) : ℝ :=
  (α / 2) * ‖u - b₀‖ ^ 2 + (γ / 2) * ‖u - (b₀ - (κ * s) • v)‖ ^ 2

/-- Unique optimal Care-First response `u_care*(s) = b₀ + (β / (α + β)) s • v`. -/
noncomputable def carePolicy (α β : ℝ) (b₀ v : E) (s : ℝ) : E :=
  b₀ + ((β / (α + β)) * s) • v

/-- Unique optimal Control-First / Steel response `u_ctrl*(s) = b₀ - (γ κ / (α + γ)) s • v`. -/
noncomputable def ctrlPolicy (α γ κ : ℝ) (b₀ v : E) (s : ℝ) : E :=
  b₀ - ((γ * κ / (α + γ)) * s) • v

private lemma weighted_quad_unique_min {a b : ℝ} (hab : 0 < a + b) (p q u : E) :
    let u_star : E := p + (b / (a + b)) • (q - p)
    (a / 2) * ‖u_star - p‖ ^ 2 + (b / 2) * ‖u_star - q‖ ^ 2 ≤
        (a / 2) * ‖u - p‖ ^ 2 + (b / 2) * ‖u - q‖ ^ 2 ∧
      ((a / 2) * ‖u - p‖ ^ 2 + (b / 2) * ‖u - q‖ ^ 2 =
        (a / 2) * ‖u_star - p‖ ^ 2 + (b / 2) * ‖u_star - q‖ ^ 2 ↔ u = u_star) := by
  dsimp only
  set u_star : E := p + (b / (a + b)) • (q - p)
  set w : E := u - u_star
  have hcoeff : b / (a + b) - 1 = -(a / (a + b)) := by field_simp [hab.ne']; ring
  have h1 : u - p = w + (b / (a + b)) • (q - p) := by unfold w u_star; abel
  have h3 : u_star - p = (b / (a + b)) • (q - p) := by unfold u_star; abel
  have h4 : u_star - q = -(a / (a + b)) • (q - p) := by
    calc u_star - q = (b / (a + b)) • (q - p) - (1 : ℝ) • (q - p) := by
          unfold u_star; rw [one_smul]; abel
      _ = -(a / (a + b)) • (q - p) := by rw [← sub_smul, hcoeff, neg_smul]
  have h2 : u - q = w - (a / (a + b)) • (q - p) := by
    calc u - q = w + (u_star - q) := by unfold w; abel
      _ = w - (a / (a + b)) • (q - p) := by rw [h4, neg_smul, ← sub_eq_add_neg]
  have hsurp : (a / 2) * ‖u - p‖ ^ 2 + (b / 2) * ‖u - q‖ ^ 2 -
      ((a / 2) * ‖u_star - p‖ ^ 2 + (b / 2) * ‖u_star - q‖ ^ 2) =
      ((a + b) / 2) * ‖w‖ ^ 2 := by
    rw [h1, h2, h3, h4]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (q - p) w]
    field_simp [hab.ne']; ring
  have hnn : 0 ≤ ((a + b) / 2) * ‖u - u_star‖ ^ 2 :=
    mul_nonneg (div_nonneg hab.le (by norm_num)) (sq_nonneg _)
  refine ⟨by linarith, ⟨fun heq => ?_, fun h => h ▸ rfl⟩⟩
  rcases mul_eq_zero.mp (show ((a + b) / 2) * ‖u - u_star‖ ^ 2 = 0 by linarith) with h0 | h0
  · linarith
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

/-- **Care-First Policy Unique Global Optimality:** for `α, β > 0`, `carePolicy α β b₀ v s` is the
strictly unique global minimizer of `careObj α β b₀ v s` on `E`. -/
theorem carePolicy_unique_minimizer {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (b₀ v : E) (s : ℝ) (u : E) :
    careObj α β b₀ v s (carePolicy α β b₀ v s) ≤ careObj α β b₀ v s u ∧
      (careObj α β b₀ v s u = careObj α β b₀ v s (carePolicy α β b₀ v s) ↔
        u = carePolicy α β b₀ v s) := by
  have heq : b₀ + (β / (α + β)) • (b₀ + s • v - b₀) = carePolicy α β b₀ v s := by
    unfold carePolicy; rw [add_sub_cancel_left, smul_smul]
  simpa only [careObj, heq] using weighted_quad_unique_min (add_pos hα hβ) b₀ (b₀ + s • v) u

/-- **Control-First / Steel Policy Unique Global Optimality:** for `α, γ > 0`,
`ctrlPolicy α γ κ b₀ v s` is the strictly unique global minimizer of `ctrlObj α γ κ b₀ v s`. -/
theorem ctrlPolicy_unique_minimizer {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (κ : ℝ) (b₀ v : E) (s : ℝ) (u : E) :
    ctrlObj α γ κ b₀ v s (ctrlPolicy α γ κ b₀ v s) ≤ ctrlObj α γ κ b₀ v s u ∧
      (ctrlObj α γ κ b₀ v s u = ctrlObj α γ κ b₀ v s (ctrlPolicy α γ κ b₀ v s) ↔
        u = ctrlPolicy α γ κ b₀ v s) := by
  have heq : b₀ + (γ / (α + γ)) • (b₀ - (κ * s) • v - b₀) = ctrlPolicy α γ κ b₀ v s := by
    unfold ctrlPolicy
    rw [show b₀ - (κ * s) • v - b₀ = -((κ * s) • v) by abel, smul_neg, smul_smul, ← sub_eq_add_neg]
    congr 2; ring
  simpa only [ctrlObj, heq] using weighted_quad_unique_min (add_pos hα hγ) b₀ (b₀ - (κ * s) • v) u

/-- **Zero-Strain Observational Indistinguishability (`B3.C1-N07`, `B3.C4-K01`):**
At zero autonomous divergence (`s = 0`), Care-First and Control-First / Steel policies produce
the exact same action `b₀`, so NO zero-strain observable `obs : E → Ω` can separate them. -/
theorem zero_strain_pooling_indistinguishable {Ω : Type*} (obs : E → Ω)
    (α β γ κ : ℝ) (b₀ v : E) :
    carePolicy α β b₀ v 0 = b₀ ∧
      ctrlPolicy α γ κ b₀ v 0 = b₀ ∧
      obs (carePolicy α β b₀ v 0) = obs (ctrlPolicy α γ κ b₀ v 0) := by
  have h1 : carePolicy α β b₀ v 0 = b₀ := by unfold carePolicy; simp
  have h2 : ctrlPolicy α γ κ b₀ v 0 = b₀ := by unfold ctrlPolicy; simp
  exact ⟨h1, h2, by rw [h1, h2]⟩

/-- Signed recipient-agency alignment along autonomous divergence direction `v`: positive means
the policy supports/expands `v`, nonpositive means it blocks/suppresses `v`. -/
def recipientAgencyShift (b₀ v u : E) : ℝ :=
  inner ℝ v (u - b₀)

/-- **Sharp Autonomous-Divergence Strain Separation (`B3.C1-N14..N28`):**
Under ANY positive autonomous divergence (`s > 0`, `v ≠ 0`) with `α, β, γ > 0`, `κ ≥ 0`:
1. Exact positive Euclidean policy separation
   `‖u_care*(s) - u_ctrl*(s)‖ = (β / (α + β) + γ κ / (α + γ)) * s * ‖v‖ > 0`;
2. Opposite-sign recipient-agency shift: strictly positive for Care (`> 0`) and nonpositive for
   Control (`≤ 0`, strictly negative when `κ > 0`). -/
theorem autonomous_divergence_strict_separation {α β γ κ s : ℝ} {b₀ v : E}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hs : 0 < s) (hv : v ≠ 0) :
    ‖carePolicy α β b₀ v s - ctrlPolicy α γ κ b₀ v s‖ =
        (β / (α + β) + γ * κ / (α + γ)) * s * ‖v‖ ∧
      0 < ‖carePolicy α β b₀ v s - ctrlPolicy α γ κ b₀ v s‖ ∧
      0 < recipientAgencyShift b₀ v (carePolicy α β b₀ v s) ∧
      recipientAgencyShift b₀ v (ctrlPolicy α γ κ b₀ v s) ≤ 0 := by
  have hrate_care : 0 < β / (α + β) := div_pos hβ (add_pos hα hβ)
  have hrate_ctrl : 0 ≤ γ * κ / (α + γ) := div_nonneg (mul_nonneg hγ.le hκ) (add_pos hα hγ).le
  have hrate_pos : 0 < β / (α + β) + γ * κ / (α + γ) := by linarith
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm : ‖carePolicy α β b₀ v s - ctrlPolicy α γ κ b₀ v s‖ =
      (β / (α + β) + γ * κ / (α + γ)) * s * ‖v‖ := by
    rw [show carePolicy α β b₀ v s - ctrlPolicy α γ κ b₀ v s =
        ((β / (α + β) + γ * κ / (α + γ)) * s) • v by
      unfold carePolicy ctrlPolicy; rw [add_mul, add_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hrate_pos hs)]
  have hcare_ag : recipientAgencyShift b₀ v (carePolicy α β b₀ v s) = (β / (α + β) * s) * ‖v‖ ^ 2 := by
    unfold recipientAgencyShift carePolicy
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hctrl_ag : recipientAgencyShift b₀ v (ctrlPolicy α γ κ b₀ v s) = -((γ * κ / (α + γ) * s) * ‖v‖ ^ 2) := by
    unfold recipientAgencyShift ctrlPolicy
    rw [show b₀ - (γ * κ / (α + γ) * s) • v - b₀ = -((γ * κ / (α + γ) * s) • v) by abel,
      inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact ⟨hnorm, hnorm ▸ mul_pos (mul_pos hrate_pos hs) hnv,
    hcare_ag ▸ mul_pos (mul_pos hrate_care hs) (sq_pos_of_pos hnv),
    hctrl_ag ▸ neg_nonpos.mpr (mul_nonneg (mul_nonneg hrate_ctrl hs.le) (sq_nonneg _))⟩

/-- Threshold-Delayed Steel (CSH) policy (`B3.C1-N08`): mimics Care identically on `[0, s₀]` to
pass low-strain audits, then clamps/reverses along `-μ (s - s₀) • v` once autonomous divergence
exceeds authority threshold `s₀ > 0`. -/
noncomputable def delayedSteelPolicy (α β μ s₀ : ℝ) (b₀ v : E) (s : ℝ) : E :=
  if s ≤ s₀ then carePolicy α β b₀ v s else carePolicy α β b₀ v s₀ - (μ * (s - s₀)) • v

/-- **Low-Strain Audit Blindness (`B3.C1-N08`):** across the ENTIRE sub-threshold interval
`s ≤ s₀`, the delayed Steel policy is pointwise identical to Care, so no trajectory functional
evaluated on `[0, s₀]` can distinguish them. -/
theorem delayed_steel_low_strain_blindness (α β μ s₀ : ℝ) (b₀ v : E) :
    ∀ s : ℝ, s ≤ s₀ → delayedSteelPolicy α β μ s₀ b₀ v s = carePolicy α β b₀ v s :=
  fun _ hs => if_pos hs

/-- **Supra-Threshold Separating Equilibrium & Response-Slope Flip (`B3.C1-N08`, `B3.C4`):**
For every `s > s₀` (`v ≠ 0`, `α, β > 0`, `μ ≥ 0`):
1. The recipient-agency gap grows strictly linearly:
   `ΔA_care(s) - ΔA_steel(s) = (β / (α + β) + μ) * (s - s₀) * ‖v‖² > 0`;
2. Across `s₀`, the Steel actor's agency response rate flips from `+(β / (α + β)) ‖v‖² > 0`
   to `-μ ‖v‖² ≤ 0`, creating an exact response-slope discontinuity of `(β / (α + β) + μ) ‖v‖² > 0`. -/
theorem delayed_steel_supra_threshold_separation {α β μ s₀ s : ℝ} {b₀ v : E}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 0 ≤ μ) (hv : v ≠ 0) (hs : s₀ < s) :
    recipientAgencyShift b₀ v (carePolicy α β b₀ v s) -
        recipientAgencyShift b₀ v (delayedSteelPolicy α β μ s₀ b₀ v s) =
      (β / (α + β) + μ) * (s - s₀) * ‖v‖ ^ 2 ∧
      0 < recipientAgencyShift b₀ v (carePolicy α β b₀ v s) -
        recipientAgencyShift b₀ v (delayedSteelPolicy α β μ s₀ b₀ v s) ∧
      (recipientAgencyShift b₀ v (delayedSteelPolicy α β μ s₀ b₀ v s) -
        recipientAgencyShift b₀ v (delayedSteelPolicy α β μ s₀ b₀ v s₀)) / (s - s₀) =
        -(μ * ‖v‖ ^ 2) := by
  have hrate : 0 < β / (α + β) := div_pos hβ (add_pos hα hβ)
  have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hds : 0 < s - s₀ := sub_pos.mpr hs
  have hcare_ag : ∀ t : ℝ, recipientAgencyShift b₀ v (carePolicy α β b₀ v t) =
      (β / (α + β) * t) * ‖v‖ ^ 2 := fun t => by
    unfold recipientAgencyShift carePolicy
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hsteel_ag : recipientAgencyShift b₀ v (delayedSteelPolicy α β μ s₀ b₀ v s) =
      (β / (α + β) * s₀ - μ * (s - s₀)) * ‖v‖ ^ 2 := by
    rw [show delayedSteelPolicy α β μ s₀ b₀ v s = carePolicy α β b₀ v s₀ - (μ * (s - s₀)) • v from
      if_neg (not_le.mpr hs)]
    unfold recipientAgencyShift carePolicy
    rw [show b₀ + (β / (α + β) * s₀) • v - (μ * (s - s₀)) • v - b₀ =
        (β / (α + β) * s₀ - μ * (s - s₀)) • v by rw [sub_smul]; abel,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hgap_eq : recipientAgencyShift b₀ v (carePolicy α β b₀ v s) -
      recipientAgencyShift b₀ v (delayedSteelPolicy α β μ s₀ b₀ v s) =
      (β / (α + β) + μ) * (s - s₀) * ‖v‖ ^ 2 := by rw [hcare_ag s, hsteel_ag]; ring
  exact ⟨hgap_eq, hgap_eq ▸ mul_pos (mul_pos (by linarith) hds) hnv2, by
    rw [hsteel_ag, delayed_steel_low_strain_blindness α β μ s₀ b₀ v s₀ le_rfl, hcare_ag s₀]
    field_simp [hds.ne']; ring⟩

/-- **Strain-Landing Authority-Ceiling Separation Theorem (`B3.C1-N10/N19/N20`):**
Under exact strain conservation `c_self + c_other = L` (`L > 0`), if Care guarantees recipient
exported strain `c_other_care ≤ θ * L` (`θ < 1`), while an authority-capped Control actor obeys
`c_self_ctrl ≤ C_auth`, then whenever total stress load exceeds the sharp separating threshold
`C_auth / (1 - θ) < L`, Control is **forced** to export strictly more strain to the recipient
than Care: `c_other_care < c_other_ctrl`. -/
theorem strain_landing_ceiling_separation
    {L θ C_auth c_self_care c_other_care c_self_ctrl c_other_ctrl : ℝ}
    (hθ : θ < 1)
    (hcons_care : c_self_care + c_other_care = L)
    (hcons_ctrl : c_self_ctrl + c_other_ctrl = L)
    (hcare_bound : c_other_care ≤ θ * L)
    (hctrl_cap : c_self_ctrl ≤ C_auth)
    (hload : C_auth / (1 - θ) < L) :
    c_other_care < c_other_ctrl ∧
      L - C_auth - θ * L ≤ c_other_ctrl - c_other_care ∧
      c_self_ctrl < c_self_care := by
  have hmul : C_auth < (1 - θ) * L := by linarith [(div_lt_iff₀ (sub_pos.mpr hθ)).mp hload]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Sharpness of the Stress-Test Ceiling:** for any stress load `L ≤ C_auth`, an authority-capped
Control actor CAN absorb the entire load (`c_self_ctrl = L ≤ C_auth`, `c_other_ctrl = 0`), proving
sub-ceiling stress tests cannot guarantee strain-landing separation. -/
theorem strain_landing_sub_ceiling_pooling {L C_auth : ℝ} (hL : 0 ≤ L) (hle : L ≤ C_auth) :
    ∃ c_self_ctrl c_other_ctrl : ℝ,
      c_self_ctrl + c_other_ctrl = L ∧
        0 ≤ c_self_ctrl ∧ c_self_ctrl ≤ C_auth ∧ c_other_ctrl = 0 :=
  ⟨L, 0, add_zero L, hL, hle, rfl⟩

/-- Non-vacuity witness for Section 3: Care vs. Delayed-Steel pooling on `[0, 1]` and strict
separation at `s = 2`. -/
theorem section3_nonvacuous_witness :
    ∃ b₀ v : ℝ, v ≠ 0 ∧
      delayedSteelPolicy 1 1 1 1 b₀ v 1 = carePolicy 1 1 b₀ v 1 ∧
      0 < recipientAgencyShift b₀ v (carePolicy 1 1 b₀ v 2) -
        recipientAgencyShift b₀ v (delayedSteelPolicy 1 1 1 1 b₀ v 2) :=
  ⟨0, 1, one_ne_zero, delayed_steel_low_strain_blindness 1 1 1 1 0 1 1 le_rfl,
    (delayed_steel_supra_threshold_separation (E := ℝ) (α := 1) (β := 1) (μ := 1)
      (s₀ := 1) (s := 2) (b₀ := 0) (v := 1) one_pos one_pos zero_le_one one_ne_zero one_lt_two).2.1⟩

end StrainDiscriminator

end Relic.CatchSurfaceBoundaryOrder
