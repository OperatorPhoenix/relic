import Mathlib
import Relic.TwoTimescaleEDCHysteresis.EscapeRouteHysteresis
import Relic.TwoTimescaleEDCHysteresis.BudgetFlipAndTrap

/-!
# Two-Timescale EDC Hysteresis — `canonical-rational` Rational Cubic Specialization & Double Lock-In

Sections 3B & 4 of `TwoTimescaleEDCHysteresis`: specialization of the general `R → Ω` flip-point
and trap laws to the `canonical rational-potential` rational potentials (`motiveForce`, `comfortPotential`,
`flipCubic`), plus coupled wear × budget Double Lock-In and Dual-Axis Restoration Necessity (both
general `(Φ, V)` and `canonical-rational` specializations).
-/

set_option autoImplicit false

namespace Relic.TwoTimescaleEDCHysteresis

open Filter Topology

/-! ## Section 3B: `canonical rational-potential` Rational Cubic Specialization -/

section BudgetDepletionOmegaTrap

noncomputable def motiveForce (k_b b : ℝ) : ℝ := b / (b + k_b)

noncomputable def comfortPotential (k_n b_s b : ℝ) : ℝ := k_n * (b - b_s) ^ 2 / (b + b_s)

noncomputable def reflexDrive (r₀ k_n b_s b : ℝ) : ℝ :=
  generalReflexDrive (comfortPotential k_n b_s) r₀ b

noncomputable def reflectiveDrive (k_b epa b : ℝ) : ℝ :=
  generalReflectiveDrive (motiveForce k_b) epa b

noncomputable def omegaGap (r₀ k_n k_b b_s epa b : ℝ) : ℝ :=
  generalOmegaGap (motiveForce k_b) (comfortPotential k_n b_s) r₀ epa b

def flipCubic (r₀ k_n k_b b_s epa b : ℝ) : ℝ :=
  r₀ * k_n * (b - b_s) ^ 2 * (b + k_b) - epa * b * (b + b_s)

noncomputable def budgetStep (k_b L_w : ℝ) (b c_burn D_w : ℝ) : ℝ :=
  generalBudgetStep (motiveForce k_b) L_w b c_burn D_w

noncomputable def budgetTraj (k_b L_w b₀ : ℝ) (c_burn D_w : ℕ → ℝ) : ℕ → ℝ :=
  generalBudgetTraj (motiveForce k_b) L_w b₀ c_burn D_w

noncomputable def closedLoopBudgetStep (r₀ k_n k_b b_s epa L_w c_burn D_R D_ext b : ℝ) : ℝ :=
  generalClosedLoopBudgetStep (motiveForce k_b) (comfortPotential k_n b_s) r₀ epa L_w
    c_burn D_R D_ext b

noncomputable def closedLoopBudgetTraj (r₀ k_n k_b b_s epa L_w b₀ : ℝ)
    (c_burn D_R D_ext : ℕ → ℝ) : ℕ → ℝ :=
  generalClosedLoopBudgetTraj (motiveForce k_b) (comfortPotential k_n b_s) r₀ epa L_w b₀
    c_burn D_R D_ext

theorem motiveForce_nonneg {k_b b : ℝ} (hkb : 0 < k_b) (hb : 0 ≤ b) : 0 ≤ motiveForce k_b b :=
  div_nonneg hb (by linarith)

theorem motiveForce_pos {k_b b : ℝ} (hkb : 0 < k_b) (hb : 0 < b) : 0 < motiveForce k_b b :=
  div_pos hb (by linarith)

theorem motiveForce_lt_one {k_b b : ℝ} (hkb : 0 < k_b) (hb : 0 ≤ b) : motiveForce k_b b < 1 := by
  unfold motiveForce; rw [div_lt_one (by linarith)]; linarith

theorem motiveForce_strictMono_nonneg {k_b : ℝ} (hkb : 0 < k_b) :
    StrictMonoOn (motiveForce k_b) (Set.Ici 0) := fun _ hb₁ _ hb₂ hlt => by
  unfold motiveForce
  rw [div_lt_div_iff₀ (by linarith [Set.mem_Ici.mp hb₁]) (by linarith [Set.mem_Ici.mp hb₂])]
  nlinarith

theorem comfortPotential_strictAnti_Icc {k_n b_s : ℝ} (hkn : 0 < k_n) (hbs : 0 < b_s) :
    StrictAntiOn (comfortPotential k_n b_s) (Set.Icc 0 b_s) := fun b₁ hb₁ b₂ hb₂ hlt => by
  unfold comfortPotential
  have hd₁ : 0 < b₁ + b_s := by linarith [hb₁.1]
  have hd₂ : 0 < b₂ + b_s := by linarith [hb₂.1]
  rw [div_lt_div_iff₀ hd₂ hd₁]
  have hsq : (b₂ - b_s) ^ 2 < (b₁ - b_s) ^ 2 := by nlinarith [hb₂.2]
  have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq hkn) hd₁
  have hnn : 0 ≤ k_n * (b₁ - b_s) ^ 2 := mul_nonneg hkn.le (sq_nonneg _)
  nlinarith

private theorem motiveForce_strictMono_Icc {k_b b_s : ℝ} (hkb : 0 < k_b) :
    StrictMonoOn (motiveForce k_b) (Set.Icc 0 b_s) :=
  (motiveForce_strictMono_nonneg hkb).mono fun _ hb => hb.1

private theorem motiveForce_continuousOn_Icc {k_b b_s : ℝ} (hkb : 0 < k_b) :
    ContinuousOn (motiveForce k_b) (Set.Icc 0 b_s) :=
  continuousOn_id.div (continuousOn_id.add continuousOn_const) (fun _ hb => by linarith [hb.1])

private theorem comfortPotential_continuousOn_Icc {k_n b_s : ℝ} (hbs : 0 < b_s) :
    ContinuousOn (comfortPotential k_n b_s) (Set.Icc 0 b_s) :=
  (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).div
    (continuousOn_id.add continuousOn_const) (fun _ hb => by linarith [hb.1])

theorem omegaGap_strictAnti_Icc {r₀ k_n k_b b_s epa : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa) :
    StrictAntiOn (omegaGap r₀ k_n k_b b_s epa) (Set.Icc 0 b_s) :=
  generalOmegaGap_strictAntiOn hr₀ hepa (motiveForce_strictMono_Icc hkb)
    (comfortPotential_strictAnti_Icc hkn hbs)

theorem omegaGap_continuousOn_Icc {r₀ k_n k_b b_s epa : ℝ}
    (hkb : 0 < k_b) (hbs : 0 < b_s) :
    ContinuousOn (omegaGap r₀ k_n k_b b_s epa) (Set.Icc 0 b_s) :=
  (continuousOn_const.mul (comfortPotential_continuousOn_Icc hbs)).sub
    ((motiveForce_continuousOn_Icc hkb).mul continuousOn_const)

theorem omegaGap_eq_flipCubic_div {r₀ k_n k_b b_s epa b : ℝ}
    (hkb : 0 < k_b) (hbs : 0 < b_s) (hb : 0 ≤ b) :
    omegaGap r₀ k_n k_b b_s epa b =
      flipCubic r₀ k_n k_b b_s epa b / ((b + b_s) * (b + k_b)) := by
  unfold omegaGap generalOmegaGap generalReflexDrive generalReflectiveDrive
    comfortPotential motiveForce flipCubic
  have hd1 : b + b_s ≠ 0 := by linarith
  have hd2 : b + k_b ≠ 0 := by linarith
  field_simp [hd1, hd2]

theorem omegaGap_eq_zero_iff_flipCubic_eq_zero {r₀ k_n k_b b_s epa b : ℝ}
    (hkb : 0 < k_b) (hbs : 0 < b_s) (hb : 0 ≤ b) :
    omegaGap r₀ k_n k_b b_s epa b = 0 ↔ flipCubic r₀ k_n k_b b_s epa b = 0 := by
  rw [omegaGap_eq_flipCubic_div hkb hbs hb]
  exact div_eq_zero_iff.trans (or_iff_left (mul_ne_zero (by linarith) (by linarith)))

theorem exists_unique_omega_flip_stock {r₀ k_n k_b b_s epa : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa) :
    ∃! bStar : ℝ, bStar ∈ Set.Ioo 0 b_s ∧ omegaGap r₀ k_n k_b b_s epa bStar = 0 :=
  exists_unique_general_omega_flip_stock hr₀ hepa hbs
    (motiveForce_continuousOn_Icc hkb) (comfortPotential_continuousOn_Icc hbs)
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    (by unfold motiveForce comfortPotential; rw [zero_div, zero_mul]
        exact mul_pos hr₀ (div_pos (mul_pos hkn (by nlinarith)) (by linarith)))
    (by unfold motiveForce comfortPotential; simp [sub_self]
        exact mul_pos (div_pos hbs (by linarith)) hepa)

theorem omega_dominates_iff_le_bStar {r₀ k_n k_b b_s epa bStar b : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : omegaGap r₀ k_n k_b b_s epa bStar = 0)
    (hb : b ∈ Set.Icc 0 b_s) :
    (reflectiveDrive k_b epa b ≤ reflexDrive r₀ k_n b_s b ↔ b ≤ bStar) ∧
    (reflectiveDrive k_b epa b < reflexDrive r₀ k_n b_s b ↔ b < bStar) ∧
    (reflexDrive r₀ k_n b_s b < reflectiveDrive k_b epa b ↔ bStar < b) :=
  general_omega_dominates_iff_le_bStar hr₀ hepa
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    hbStar_Ioo hbStar_eq hb

theorem bStar_strictMono_in_stress {r₀ r₀' k_n k_b b_s epa b₁ b₂ : ℝ}
    (hr₀ : 0 < r₀) (hrlt : r₀ < r₀') (hkn : 0 < k_n) (hkb : 0 < k_b)
    (hbs : 0 < b_s) (hepa : 0 < epa)
    (hb₁ : b₁ ∈ Set.Ioo 0 b_s) (heq₁ : omegaGap r₀ k_n k_b b_s epa b₁ = 0)
    (hb₂ : b₂ ∈ Set.Ioo 0 b_s) (heq₂ : omegaGap r₀' k_n k_b b_s epa b₂ = 0) :
    b₁ < b₂ :=
  general_bStar_strictMono_in_stress hr₀ hrlt hepa
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs) hb₁
    (div_pos (mul_pos hkn (sq_pos_of_ne_zero (by linarith [hb₁.2]))) (by linarith [hb₁.1]))
    heq₁ hb₂ heq₂

theorem bStar_strictMono_in_resistance {r₀ k_n k_b k_b' b_s epa b₁ b₂ : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hkblt : k_b < k_b')
    (hbs : 0 < b_s) (hepa : 0 < epa)
    (hb₁ : b₁ ∈ Set.Ioo 0 b_s) (heq₁ : omegaGap r₀ k_n k_b b_s epa b₁ = 0)
    (hb₂ : b₂ ∈ Set.Ioo 0 b_s) (heq₂ : omegaGap r₀ k_n k_b' b_s epa b₂ = 0) :
    b₁ < b₂ := by
  have hPhi_lt : motiveForce k_b' b₁ < motiveForce k_b b₁ :=
    div_lt_div_of_pos_left hb₁.1 (by linarith [hb₁.1]) (by linarith)
  exact general_bStar_strictAnti_in_capacity hr₀ hepa
    (motiveForce_strictMono_Icc (lt_trans hkb hkblt)) (comfortPotential_strictAnti_Icc hkn hbs) hb₁
    hPhi_lt heq₁ hb₂ heq₂

theorem bStar_strictAnti_in_epa {r₀ k_n k_b b_s epa epa' b₁ b₂ : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s)
    (hepa' : 0 < epa') (hepalt : epa' < epa)
    (hb₁ : b₁ ∈ Set.Ioo 0 b_s) (heq₁ : omegaGap r₀ k_n k_b b_s epa b₁ = 0)
    (hb₂ : b₂ ∈ Set.Ioo 0 b_s) (heq₂ : omegaGap r₀ k_n k_b b_s epa' b₂ = 0) :
    b₁ < b₂ :=
  general_bStar_strictAnti_in_epa hr₀ hepa' hepalt
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    hb₁ (motiveForce_pos hkb hb₁.1) heq₁ hb₂ heq₂

theorem budgetTraj_nonneg (k_b L_w b₀ : ℝ) (c_burn D_w : ℕ → ℝ) (hb₀ : 0 ≤ b₀) :
    ∀ t : ℕ, 0 ≤ budgetTraj k_b L_w b₀ c_burn D_w t :=
  generalBudgetTraj_nonneg (motiveForce k_b) L_w b₀ c_burn D_w hb₀

theorem omega_trap_invariant_without_generative_pay
    {r₀ k_n k_b b_s epa bStar L_w b₀ : ℝ} {c_burn D_w : ℕ → ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : omegaGap r₀ k_n k_b b_s epa bStar = 0)
    (hb₀_nn : 0 ≤ b₀) (hb₀_le : b₀ ≤ bStar)
    (hno_surplus : ∀ t : ℕ,
      let bt := budgetTraj k_b L_w b₀ c_burn D_w t
      D_w t ≤ L_w * bt + motiveForce k_b bt * c_burn t) :
    (∀ t : ℕ, budgetTraj k_b L_w b₀ c_burn D_w (t + 1) ≤ budgetTraj k_b L_w b₀ c_burn D_w t) ∧
    (∀ t : ℕ, budgetTraj k_b L_w b₀ c_burn D_w t ≤ b₀) ∧
    (∀ t : ℕ,
      reflectiveDrive k_b epa (budgetTraj k_b L_w b₀ c_burn D_w t) ≤
        reflexDrive r₀ k_n b_s (budgetTraj k_b L_w b₀ c_burn D_w t)) ∧
    (b₀ < bStar → ∀ t : ℕ,
      reflectiveDrive k_b epa (budgetTraj k_b L_w b₀ c_burn D_w t) <
        reflexDrive r₀ k_n b_s (budgetTraj k_b L_w b₀ c_burn D_w t)) :=
  general_omega_trap_invariant_without_generative_pay hr₀ hepa
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    hbStar_Ioo hbStar_eq hb₀_nn hb₀_le hno_surplus

theorem depletion_spiral_fizzle_tendsto_zero
    {r₀ k_n k_b b_s epa L_w b₀ : ℝ} {c_burn : ℕ → ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s)
    (hLw_pos : 0 < L_w) (hLw_lt : L_w < 1) (hb₀_nn : 0 ≤ b₀)
    (hburn_nn : ∀ t : ℕ, 0 ≤ c_burn t) :
    let b := budgetTraj k_b L_w b₀ c_burn (fun _ => 0)
    (∀ t : ℕ, b t ≤ (1 - L_w) ^ t * b₀) ∧
    Tendsto b atTop (nhds 0) ∧
    Tendsto (fun t => motiveForce k_b (b t)) atTop (nhds 0) ∧
    Tendsto (fun t => reflectiveDrive k_b epa (b t) / reflexDrive r₀ k_n b_s (b t)) atTop (nhds 0) :=
  general_depletion_spiral_fizzle_tendsto_zero hr₀
    (continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith))
    (by unfold motiveForce; simp) (fun _ hb => motiveForce_nonneg hkb hb)
    ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)).div
      (continuousAt_id.add continuousAt_const) (by linarith))
    (div_pos (mul_pos hkn (by nlinarith)) (by linarith)).ne' hLw_pos hLw_lt hb₀_nn hburn_nn

theorem endogenous_R_pay_cannot_escape_omega_trap
    {r₀ k_n k_b b_s epa bStar L_w b₀ : ℝ} {c_burn D_R : ℕ → ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : omegaGap r₀ k_n k_b b_s epa bStar = 0)
    (hLw : 0 ≤ L_w) (hb₀_nn : 0 ≤ b₀) (hb₀_le : b₀ ≤ bStar)
    (hburn_nn : ∀ t : ℕ, 0 ≤ c_burn t) :
    let b := closedLoopBudgetTraj r₀ k_n k_b b_s epa L_w b₀ c_burn D_R (fun _ => 0)
    ∀ t : ℕ,
      0 ≤ b t ∧ b t ≤ bStar ∧
      ¬ (reflexDrive r₀ k_n b_s (b t) < reflectiveDrive k_b epa (b t)) :=
  general_endogenous_R_pay_cannot_escape_omega_trap hr₀ hepa
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    (fun _ hb => motiveForce_nonneg hkb hb) hbStar_Ioo hbStar_eq hLw hb₀_nn hb₀_le hburn_nn

end BudgetDepletionOmegaTrap

/-! ## Section 4: Coupled Wear × Budget Double Lock-In & Dual-Axis Restoration Necessity -/

section DoubleLockIn

/-- Wear-inflated operating burn cost `c(W) = c₀ + γ_W · W`. -/
def wearBurnCost (c₀ γ_W W : ℝ) : ℝ := c₀ + γ_W * W

/-- **General Wear-Induced Insolvency Forces Finite-Time `R → Ω` Entry.** -/
theorem general_wear_induced_insolvency_forces_omega_entry
    {Φ V : ℝ → ℝ} {r₀ epa b_s bStar L_w b₀ c₀ γ_W W D_R η : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ V r₀ epa bStar = 0)
    (hLw : 0 ≤ L_w) (hb₀_le : b₀ ≤ b_s)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W)
    (hη : 0 < η)
    (hinsolv : D_R + η ≤ Φ bStar * wearBurnCost c₀ γ_W W) :
    let b := generalClosedLoopBudgetTraj Φ V r₀ epa L_w b₀
      (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0)
    ∃ T : ℕ, T ≤ Nat.ceil ((b₀ - bStar) / η) ∧ b T ≤ bStar := by
  intro b
  by_contra hnever; push Not at hnever
  let N : ℕ := Nat.ceil ((b₀ - bStar) / η)
  have hall : ∀ k ≤ N, bStar < b k ∧ b k ≤ b₀ - (k : ℝ) * η := fun k hk => by
    induction k with
    | zero => exact ⟨hnever 0 (Nat.zero_le N), by simp [b, generalClosedLoopBudgetTraj]⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hbm_gt, hbm_le⟩
      have hbm_pos := lt_trans hbStar_Ioo.1 hbm_gt
      have hbm_le_bs : b m ≤ b_s := by nlinarith [mul_nonneg (Nat.cast_nonneg m) hη.le]
      have hPhi_gt := hΦ_mono ⟨hbStar_Ioo.1.le, hbStar_Ioo.2.le⟩ ⟨hbm_pos.le, hbm_le_bs⟩ hbm_gt
      have hburn_ge := hinsolv.trans (mul_le_mul_of_nonneg_right hPhi_gt.le hc_nn)
      have hR_dom := (general_omega_dominates_iff_le_bStar hr₀ hepa hΦ_mono hV_anti hbStar_Ioo
        hbStar_eq ⟨hbm_pos.le, hbm_le_bs⟩).2.2.mpr hbm_gt
      have hnext_gt := hnever (m + 1) hk
      have hnext_pos := lt_trans hbStar_Ioo.1 hnext_gt
      have hnext_eq : b (m + 1) = b m * (1 - L_w) - Φ (b m) * wearBurnCost c₀ γ_W W + D_R := by
        simp only [b, generalClosedLoopBudgetTraj, generalClosedLoopBudgetStep, if_pos hR_dom,
          add_zero, generalBudgetStep] at hnext_pos ⊢
        exact max_eq_right (by_contra fun hle => by rw [max_eq_left (not_le.mp hle).le] at hnext_pos; linarith)
      refine ⟨hnext_gt, ?_⟩
      have := mul_nonneg hLw hbm_pos.le
      rw [hnext_eq, Nat.cast_add, Nat.cast_one]; nlinarith
  rcases hall N le_rfl with ⟨hbN_gt, hbN_le⟩
  have hNη : b₀ - bStar ≤ (N : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  linarith

/-- **General Single-Axis Budget Bailout Permanently Relapses Without Wear Repair.** -/
theorem general_single_axis_budget_bailout_relapses_without_wear_repair
    {Φ V : ℝ → ℝ} {r₀ epa b_s bStar L_w b_bail c₀ γ_W W D_R η : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hΦ_nn : ∀ b : ℝ, 0 ≤ b → 0 ≤ Φ b)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ V r₀ epa bStar = 0)
    (hLw : 0 ≤ L_w) (hbail_nn : 0 ≤ b_bail) (hbail_le : b_bail ≤ b_s)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W)
    (hη : 0 < η)
    (hinsolv : D_R + η ≤ Φ bStar * wearBurnCost c₀ γ_W W) :
    let b := generalClosedLoopBudgetTraj Φ V r₀ epa L_w b_bail
      (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0)
    ∃ T : ℕ, T ≤ Nat.ceil ((b_bail - bStar) / η) ∧
      ∀ t : ℕ, b (T + t) ≤ bStar ∧
        ¬ (generalReflexDrive V r₀ (b (T + t)) < generalReflectiveDrive Φ epa (b (T + t))) := by
  intro b
  rcases general_wear_induced_insolvency_forces_omega_entry hr₀ hepa hΦ_mono hV_anti
    hbStar_Ioo hbStar_eq hLw hbail_le hc_nn hη hinsolv with ⟨T, hT_le, hbT_le⟩
  have hshift : ∀ t : ℕ, b (T + t) = generalClosedLoopBudgetTraj Φ V r₀ epa L_w (b T)
      (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0) t := fun t => by
    induction t with
    | zero => simp [b, generalClosedLoopBudgetTraj]
    | succ k ih => rw [← Nat.add_assoc]; simp only [b, generalClosedLoopBudgetTraj] at ih ⊢; rw [ih]
  have hbT_nn : 0 ≤ b T := by cases T <;> [exact hbail_nn; exact le_max_left _ _]
  refine ⟨T, hT_le, fun t => ?_⟩
  rw [hshift t]
  have htrap := general_endogenous_R_pay_cannot_escape_omega_trap hr₀ hepa hΦ_mono hV_anti hΦ_nn
    hbStar_Ioo hbStar_eq hLw hbT_nn hbT_le (fun _ => hc_nn) (D_R := fun _ => D_R) t
  exact ⟨htrap.2.1, htrap.2.2⟩

/-- **General Double Lock-In & Dual-Axis Restoration Necessity Theorem.** -/
theorem general_double_lock_in_dual_axis_restoration_necessity
    {Φ V : ℝ → ℝ} {r₀ epa b_s bStar L_w c₀ γ_W D_R η : ℝ}
    {m₀ s₀ β_E β_W c_E c_W u₀ E W b : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hΦ_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Φ x)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ V r₀ epa bStar = 0)
    (hLw : 0 ≤ L_w) (hγW : 0 < γ_W) (hη : 0 < η)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W)
    (hbarrier : m₀ < c_E * E + c_W * W)
    (hinsolv : D_R + η ≤ Φ bStar * wearBurnCost c₀ γ_W W)
    (hb_nn : 0 ≤ b) (hb_le : b ≤ bStar) :
    (escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u₀ E W < 0 ∧
      ∀ t : ℕ,
        generalClosedLoopBudgetTraj Φ V r₀ epa L_w b
          (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0) t ≤ bStar) ∧
    (∀ b_bail : ℝ, 0 ≤ b_bail → b_bail ≤ b_s →
      ∃ T : ℕ, T ≤ Nat.ceil ((b_bail - bStar) / η) ∧
        ∀ t : ℕ,
          generalClosedLoopBudgetTraj Φ V r₀ epa L_w b_bail
            (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0) (T + t) ≤ bStar) ∧
    (∀ W' b' : ℝ, b' ∈ Set.Icc 0 b_s →
      generalReflexDrive V r₀ b' < generalReflectiveDrive Φ epa b' →
      b' ≤ generalClosedLoopBudgetStep Φ V r₀ epa L_w (wearBurnCost c₀ γ_W W') D_R 0 b' →
      bStar < b' ∧ W' ≤ (D_R / Φ b' - c₀) / γ_W ∧ W' < W) := by
  refine ⟨⟨by unfold escapeMarginAffine; linarith, fun t =>
      (general_endogenous_R_pay_cannot_escape_omega_trap hr₀ hepa hΦ_mono hV_anti hΦ_nn
        hbStar_Ioo hbStar_eq hLw hb_nn hb_le (fun _ => hc_nn) (D_R := fun _ => D_R) t).2.1⟩,
    fun b_bail hbail_nn hbail_le =>
      let ⟨T, hT_le, hrel⟩ := general_single_axis_budget_bailout_relapses_without_wear_repair
        hr₀ hepa hΦ_mono hV_anti hΦ_nn hbStar_Ioo hbStar_eq hLw hbail_nn hbail_le hc_nn hη hinsolv
      ⟨T, hT_le, fun t => (hrel t).1⟩,
    fun W' b' hb'_Icc hR_dom hsustain => ?_⟩
  have hb'_gt := (general_omega_dominates_iff_le_bStar hr₀ hepa hΦ_mono hV_anti hbStar_Ioo
    hbStar_eq hb'_Icc).2.2.mp hR_dom
  have hb'_pos := lt_trans hbStar_Ioo.1 hb'_gt
  have hPhi_gt := hΦ_mono ⟨hbStar_Ioo.1.le, hbStar_Ioo.2.le⟩ hb'_Icc hb'_gt
  have hPhi_pos : 0 < Φ b' := lt_trans (lt_of_le_of_lt (hΦ_nn 0 le_rfl)
    (hΦ_mono ⟨le_rfl, hbStar_Ioo.1.le.trans hbStar_Ioo.2.le⟩ ⟨hbStar_Ioo.1.le, hbStar_Ioo.2.le⟩
      hbStar_Ioo.1)) hPhi_gt
  have hstep_ge : b' ≤ b' * (1 - L_w) - Φ b' * wearBurnCost c₀ γ_W W' + D_R := by
    simp only [generalClosedLoopBudgetStep, if_pos hR_dom, add_zero, generalBudgetStep] at hsustain
    exact (le_max_iff.mp hsustain).elim (fun h => by linarith) id
  have hLw_b' := mul_nonneg hLw hb'_pos.le
  have hburn_le : Φ b' * wearBurnCost c₀ γ_W W' ≤ D_R := by nlinarith
  have hcW'_le : wearBurnCost c₀ γ_W W' ≤ D_R / Φ b' := (le_div_iff₀ hPhi_pos).mpr (by linarith)
  have hburn_W := hinsolv.trans (mul_le_mul_of_nonneg_right hPhi_gt.le hc_nn)
  have hcW'_lt_cW : wearBurnCost c₀ γ_W W' < wearBurnCost c₀ γ_W W := by nlinarith
  unfold wearBurnCost at hcW'_le hcW'_lt_cW
  exact ⟨hb'_gt, (le_div_iff₀ hγW).mpr (by linarith), by nlinarith⟩

theorem wear_induced_insolvency_forces_omega_entry
    {r₀ k_n k_b b_s epa bStar L_w b₀ c₀ γ_W W D_R η : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : omegaGap r₀ k_n k_b b_s epa bStar = 0)
    (hLw : 0 ≤ L_w) (hb₀_le : b₀ ≤ b_s)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W)
    (hη : 0 < η)
    (hinsolv : D_R + η ≤ motiveForce k_b bStar * wearBurnCost c₀ γ_W W) :
    let b := closedLoopBudgetTraj r₀ k_n k_b b_s epa L_w b₀
      (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0)
    ∃ T : ℕ, T ≤ Nat.ceil ((b₀ - bStar) / η) ∧ b T ≤ bStar :=
  general_wear_induced_insolvency_forces_omega_entry hr₀ hepa
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    hbStar_Ioo hbStar_eq hLw hb₀_le hc_nn hη hinsolv

theorem single_axis_budget_bailout_relapses_without_wear_repair
    {r₀ k_n k_b b_s epa bStar L_w b_bail c₀ γ_W W D_R η : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : omegaGap r₀ k_n k_b b_s epa bStar = 0)
    (hLw : 0 ≤ L_w) (hbail_nn : 0 ≤ b_bail) (hbail_le : b_bail ≤ b_s)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W)
    (hη : 0 < η)
    (hinsolv : D_R + η ≤ motiveForce k_b bStar * wearBurnCost c₀ γ_W W) :
    let b := closedLoopBudgetTraj r₀ k_n k_b b_s epa L_w b_bail
      (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0)
    ∃ T : ℕ, T ≤ Nat.ceil ((b_bail - bStar) / η) ∧
      ∀ t : ℕ, b (T + t) ≤ bStar ∧
        ¬ (reflexDrive r₀ k_n b_s (b (T + t)) < reflectiveDrive k_b epa (b (T + t))) :=
  general_single_axis_budget_bailout_relapses_without_wear_repair hr₀ hepa
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    (fun _ hb => motiveForce_nonneg hkb hb) hbStar_Ioo hbStar_eq hLw hbail_nn hbail_le
    hc_nn hη hinsolv

theorem double_lock_in_dual_axis_restoration_necessity
    {r₀ k_n k_b b_s epa bStar L_w c₀ γ_W D_R η : ℝ}
    {m₀ s₀ β_E β_W c_E c_W u₀ E W b : ℝ}
    (hr₀ : 0 < r₀) (hkn : 0 < k_n) (hkb : 0 < k_b) (hbs : 0 < b_s) (hepa : 0 < epa)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : omegaGap r₀ k_n k_b b_s epa bStar = 0)
    (hLw : 0 ≤ L_w) (hγW : 0 < γ_W) (hη : 0 < η)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W)
    (hbarrier : m₀ < c_E * E + c_W * W)
    (hinsolv : D_R + η ≤ motiveForce k_b bStar * wearBurnCost c₀ γ_W W)
    (hb_nn : 0 ≤ b) (hb_le : b ≤ bStar) :
    (escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u₀ E W < 0 ∧
      ∀ t : ℕ,
        closedLoopBudgetTraj r₀ k_n k_b b_s epa L_w b
          (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0) t ≤ bStar) ∧
    (∀ b_bail : ℝ, 0 ≤ b_bail → b_bail ≤ b_s →
      ∃ T : ℕ, T ≤ Nat.ceil ((b_bail - bStar) / η) ∧
        ∀ t : ℕ,
          closedLoopBudgetTraj r₀ k_n k_b b_s epa L_w b_bail
            (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0) (T + t) ≤ bStar) ∧
    (∀ W' b' : ℝ, b' ∈ Set.Icc 0 b_s →
      reflexDrive r₀ k_n b_s b' < reflectiveDrive k_b epa b' →
      b' ≤ closedLoopBudgetStep r₀ k_n k_b b_s epa L_w (wearBurnCost c₀ γ_W W') D_R 0 b' →
      bStar < b' ∧ W' ≤ (D_R / motiveForce k_b b' - c₀) / γ_W ∧ W' < W) :=
  general_double_lock_in_dual_axis_restoration_necessity hr₀ hepa
    (motiveForce_strictMono_Icc hkb) (comfortPotential_strictAnti_Icc hkn hbs)
    (fun _ hb => motiveForce_nonneg hkb hb) hbStar_Ioo hbStar_eq hLw hγW hη hc_nn hbarrier
    hinsolv hb_nn hb_le

end DoubleLockIn

end Relic.TwoTimescaleEDCHysteresis
