import Mathlib

/-!
# Two-Timescale EDC Hysteresis — General Monotone Potentials (`R → Ω` Flip-Point & Trap)

Section 3A of `TwoTimescaleEDCHysteresis`: general strictly increasing capacity `Φ` and strictly
decreasing discomfort `V` on `[0, b_s]`, unique critical flip stock `b*`, sharp 3-way `R/Ω` regime
classification, comparative statics in stress/capacity/epa, absorbing `Ω` trap, geometric fizzle
convergence, and closed-loop endogenous `R`-pay trap invariance.
-/

set_option autoImplicit false

namespace Relic.TwoTimescaleEDCHysteresis

open Filter Topology

section GeneralBudgetOmegaTrap

/-- General innate reflex/rest drive `r₀ · V(b)`. -/
def generalReflexDrive (V : ℝ → ℝ) (r₀ b : ℝ) : ℝ := r₀ * V b

/-- General reflective drive floor `Φ(b) · epa`. -/
def generalReflectiveDrive (Φ : ℝ → ℝ) (epa b : ℝ) : ℝ := Φ b * epa

/-- General signed `Ω`-over-`R` dominance gap `g(b) = r₀ V(b) - Φ(b) · epa`. -/
def generalOmegaGap (Φ V : ℝ → ℝ) (r₀ epa b : ℝ) : ℝ :=
  generalReflexDrive V r₀ b - generalReflectiveDrive Φ epa b

/-- General discrete budget update law `b_{t+1} = max 0 (b_t (1 - L_w) - Φ(b_t) c_burn + D_w)`. -/
def generalBudgetStep (Φ : ℝ → ℝ) (L_w b c_burn D_w : ℝ) : ℝ :=
  max 0 (b * (1 - L_w) - Φ b * c_burn + D_w)

/-- General budget trajectory under burn sequence `c_burn` and generative pay `D_w`. -/
def generalBudgetTraj (Φ : ℝ → ℝ) (L_w b₀ : ℝ) (c_burn D_w : ℕ → ℝ) : ℕ → ℝ
  | 0 => b₀
  | t + 1 => generalBudgetStep Φ L_w (generalBudgetTraj Φ L_w b₀ c_burn D_w t) (c_burn t) (D_w t)

/-- General closed-loop budget step earning endogenous `R`-pay `D_R` iff `R` strictly dominates `Ω`. -/
noncomputable def generalClosedLoopBudgetStep (Φ V : ℝ → ℝ)
    (r₀ epa L_w c_burn D_R D_ext b : ℝ) : ℝ :=
  let D_endo := if generalReflexDrive V r₀ b < generalReflectiveDrive Φ epa b then D_R else 0
  generalBudgetStep Φ L_w b c_burn (D_endo + D_ext)

/-- General closed-loop budget trajectory under endogenous `R`-gated pay `D_R` and exogenous `D_ext`. -/
noncomputable def generalClosedLoopBudgetTraj (Φ V : ℝ → ℝ) (r₀ epa L_w b₀ : ℝ)
    (c_burn D_R D_ext : ℕ → ℝ) : ℕ → ℝ
  | 0 => b₀
  | t + 1 =>
    generalClosedLoopBudgetStep Φ V r₀ epa L_w (c_burn t) (D_R t) (D_ext t)
      (generalClosedLoopBudgetTraj Φ V r₀ epa L_w b₀ c_burn D_R D_ext t)

theorem generalBudgetTraj_nonneg (Φ : ℝ → ℝ) (L_w b₀ : ℝ) (c_burn D_w : ℕ → ℝ) (hb₀ : 0 ≤ b₀) :
    ∀ t : ℕ, 0 ≤ generalBudgetTraj Φ L_w b₀ c_burn D_w t
  | 0 => hb₀
  | _ + 1 => le_max_left _ _

theorem generalOmegaGap_strictAntiOn {Φ V : ℝ → ℝ} {r₀ epa b_s : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s)) :
    StrictAntiOn (generalOmegaGap Φ V r₀ epa) (Set.Icc 0 b_s) := fun _ hb₁ _ hb₂ hlt => by
  unfold generalOmegaGap generalReflexDrive generalReflectiveDrive
  linarith [mul_lt_mul_of_pos_left (hV_anti hb₁ hb₂ hlt) hr₀,
    mul_lt_mul_of_pos_right (hΦ_mono hb₁ hb₂ hlt) hepa]

/-- **General Exact Existence & Uniqueness of the `R → Ω` Critical Flip Stock.** -/
theorem exists_unique_general_omega_flip_stock {Φ V : ℝ → ℝ} {r₀ epa b_s : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa) (hbs : 0 < b_s)
    (hΦ_cont : ContinuousOn Φ (Set.Icc 0 b_s))
    (hV_cont : ContinuousOn V (Set.Icc 0 b_s))
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hcross0 : Φ 0 * epa < r₀ * V 0)
    (hcrossbs : r₀ * V b_s < Φ b_s * epa) :
    ∃! bStar : ℝ, bStar ∈ Set.Ioo 0 b_s ∧ generalOmegaGap Φ V r₀ epa bStar = 0 := by
  have hg0 : 0 < generalOmegaGap Φ V r₀ epa 0 := by
    unfold generalOmegaGap generalReflexDrive generalReflectiveDrive; linarith
  have hgbs : generalOmegaGap Φ V r₀ epa b_s < 0 := by
    unfold generalOmegaGap generalReflexDrive generalReflectiveDrive; linarith
  have hcont : ContinuousOn (generalOmegaGap Φ V r₀ epa) (Set.Icc 0 b_s) :=
    (continuousOn_const.mul hV_cont).sub (hΦ_cont.mul continuousOn_const)
  rcases intermediate_value_Icc' hbs.le hcont ⟨hgbs.le, hg0.le⟩ with ⟨bStar, hbStar_Icc, hbStar_eq⟩
  have hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s :=
    ⟨lt_of_le_of_ne hbStar_Icc.1 (fun h => by subst h; linarith),
     lt_of_le_of_ne hbStar_Icc.2 (fun h => by subst h; linarith)⟩
  refine ⟨bStar, ⟨hbStar_Ioo, hbStar_eq⟩, fun b' ⟨hb'_Ioo, hb'_eq⟩ => ?_⟩
  have hanti := generalOmegaGap_strictAntiOn hr₀ hepa hΦ_mono hV_anti
  rcases lt_trichotomy b' bStar with hlt | heq | hgt
  · linarith [hanti ⟨hb'_Ioo.1.le, hb'_Ioo.2.le⟩ hbStar_Icc hlt]
  · exact heq
  · linarith [hanti hbStar_Icc ⟨hb'_Ioo.1.le, hb'_Ioo.2.le⟩ hgt]

/-- **General Sharp 3-Way `R / Ω` Regime Classification on `[0, b_s]`.** -/
theorem general_omega_dominates_iff_le_bStar {Φ V : ℝ → ℝ} {r₀ epa b_s bStar b : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ V r₀ epa bStar = 0)
    (hb : b ∈ Set.Icc 0 b_s) :
    (generalReflectiveDrive Φ epa b ≤ generalReflexDrive V r₀ b ↔ b ≤ bStar) ∧
    (generalReflectiveDrive Φ epa b < generalReflexDrive V r₀ b ↔ b < bStar) ∧
    (generalReflexDrive V r₀ b < generalReflectiveDrive Φ epa b ↔ bStar < b) := by
  have hanti := generalOmegaGap_strictAntiOn hr₀ hepa hΦ_mono hV_anti
  have hbS : bStar ∈ Set.Icc 0 b_s := ⟨hbStar_Ioo.1.le, hbStar_Ioo.2.le⟩
  have hlt_bS : b < bStar → generalReflectiveDrive Φ epa b < generalReflexDrive V r₀ b := fun h => by
    have := hanti hb hbS h; unfold generalOmegaGap at *; linarith
  have hgt_bS : bStar < b → generalReflexDrive V r₀ b < generalReflectiveDrive Φ epa b := fun h => by
    have := hanti hbS hb h; unfold generalOmegaGap at *; linarith
  have heq_bS : b = bStar → generalReflectiveDrive Φ epa b = generalReflexDrive V r₀ b := fun h => by
    subst h; unfold generalOmegaGap at hbStar_eq; linarith
  refine ⟨⟨fun h => by_contra fun hgt => by linarith [hgt_bS (not_le.mp hgt)],
      fun h => (eq_or_lt_of_le h).elim (fun e => (heq_bS e).le) (fun l => (hlt_bS l).le)⟩,
    ⟨fun h => by_contra fun hge => (eq_or_lt_of_le (not_lt.mp hge)).elim
        (fun e => by linarith [heq_bS e.symm]) (fun l => by linarith [hgt_bS l]), hlt_bS⟩,
    ⟨fun h => by_contra fun hle => (eq_or_lt_of_le (not_lt.mp hle)).elim
        (fun e => by linarith [heq_bS e]) (fun l => by linarith [hlt_bS l]), hgt_bS⟩⟩

theorem general_bStar_strictMono_in_stress {Φ V : ℝ → ℝ} {r₀ r₀' epa b_s b₁ b₂ : ℝ}
    (hr₀ : 0 < r₀) (hrlt : r₀ < r₀') (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hb₁ : b₁ ∈ Set.Ioo 0 b_s) (hV₁_pos : 0 < V b₁)
    (heq₁ : generalOmegaGap Φ V r₀ epa b₁ = 0)
    (hb₂ : b₂ ∈ Set.Ioo 0 b_s) (heq₂ : generalOmegaGap Φ V r₀' epa b₂ = 0) :
    b₁ < b₂ :=
  (general_omega_dominates_iff_le_bStar (lt_trans hr₀ hrlt) hepa hΦ_mono hV_anti hb₂ heq₂
    ⟨hb₁.1.le, hb₁.2.le⟩).2.1.mp (by unfold generalOmegaGap generalReflexDrive at *; nlinarith)

theorem general_bStar_strictAnti_in_capacity {Φ Φ' V : ℝ → ℝ} {r₀ epa b_s b₁ b₂ : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ'_mono : StrictMonoOn Φ' (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hb₁ : b₁ ∈ Set.Ioo 0 b_s) (hcap_lt : Φ' b₁ < Φ b₁)
    (heq₁ : generalOmegaGap Φ V r₀ epa b₁ = 0)
    (hb₂ : b₂ ∈ Set.Ioo 0 b_s) (heq₂ : generalOmegaGap Φ' V r₀ epa b₂ = 0) :
    b₁ < b₂ :=
  (general_omega_dominates_iff_le_bStar hr₀ hepa hΦ'_mono hV_anti hb₂ heq₂
    ⟨hb₁.1.le, hb₁.2.le⟩).2.1.mp (by unfold generalOmegaGap generalReflectiveDrive at *; nlinarith)

theorem general_bStar_strictAnti_in_epa {Φ V : ℝ → ℝ} {r₀ epa epa' b_s b₁ b₂ : ℝ}
    (hr₀ : 0 < r₀) (hepa' : 0 < epa') (hepalt : epa' < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hb₁ : b₁ ∈ Set.Ioo 0 b_s) (hΦ₁_pos : 0 < Φ b₁)
    (heq₁ : generalOmegaGap Φ V r₀ epa b₁ = 0)
    (hb₂ : b₂ ∈ Set.Ioo 0 b_s) (heq₂ : generalOmegaGap Φ V r₀ epa' b₂ = 0) :
    b₁ < b₂ :=
  (general_omega_dominates_iff_le_bStar hr₀ hepa' hΦ_mono hV_anti hb₂ heq₂
    ⟨hb₁.1.le, hb₁.2.le⟩).2.1.mp (by unfold generalOmegaGap generalReflectiveDrive at *; nlinarith)

/-- **General Budget-Depletion `R → Ω` Trap Theorem.** -/
theorem general_omega_trap_invariant_without_generative_pay
    {Φ V : ℝ → ℝ} {r₀ epa b_s bStar L_w b₀ : ℝ} {c_burn D_w : ℕ → ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ V r₀ epa bStar = 0)
    (hb₀_nn : 0 ≤ b₀) (hb₀_le : b₀ ≤ bStar)
    (hno_surplus : ∀ t : ℕ,
      let bt := generalBudgetTraj Φ L_w b₀ c_burn D_w t
      D_w t ≤ L_w * bt + Φ bt * c_burn t) :
    (∀ t : ℕ, generalBudgetTraj Φ L_w b₀ c_burn D_w (t + 1) ≤
      generalBudgetTraj Φ L_w b₀ c_burn D_w t) ∧
    (∀ t : ℕ, generalBudgetTraj Φ L_w b₀ c_burn D_w t ≤ b₀) ∧
    (∀ t : ℕ,
      generalReflectiveDrive Φ epa (generalBudgetTraj Φ L_w b₀ c_burn D_w t) ≤
        generalReflexDrive V r₀ (generalBudgetTraj Φ L_w b₀ c_burn D_w t)) ∧
    (b₀ < bStar → ∀ t : ℕ,
      generalReflectiveDrive Φ epa (generalBudgetTraj Φ L_w b₀ c_burn D_w t) <
        generalReflexDrive V r₀ (generalBudgetTraj Φ L_w b₀ c_burn D_w t)) := by
  have hstep_le : ∀ t : ℕ,
      generalBudgetTraj Φ L_w b₀ c_burn D_w (t + 1) ≤ generalBudgetTraj Φ L_w b₀ c_burn D_w t := fun t => by
    have hnn := generalBudgetTraj_nonneg Φ L_w b₀ c_burn D_w hb₀_nn t
    have hns := hno_surplus t; dsimp only at hns
    simp only [generalBudgetTraj, generalBudgetStep]
    exact max_le hnn (by linarith)
  have hle_b₀ : ∀ t : ℕ, generalBudgetTraj Φ L_w b₀ c_burn D_w t ≤ b₀ := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ k ih => exact (hstep_le k).trans ih
  refine ⟨hstep_le, hle_b₀, fun t => ?_, fun hlt t => ?_⟩
  · have hbt_le := (hle_b₀ t).trans hb₀_le
    exact (general_omega_dominates_iff_le_bStar hr₀ hepa hΦ_mono hV_anti hbStar_Ioo hbStar_eq
      ⟨generalBudgetTraj_nonneg Φ L_w b₀ c_burn D_w hb₀_nn t, hbt_le.trans hbStar_Ioo.2.le⟩).1.mpr hbt_le
  · have hbt_lt := lt_of_le_of_lt (hle_b₀ t) hlt
    exact (general_omega_dominates_iff_le_bStar hr₀ hepa hΦ_mono hV_anti hbStar_Ioo hbStar_eq
      ⟨generalBudgetTraj_nonneg Φ L_w b₀ c_burn D_w hb₀_nn t, hbt_lt.le.trans hbStar_Ioo.2.le⟩).2.1.mpr hbt_lt

/-- **General `ω → 1` Depletion Spiral & Fizzle Convergence Theorem.** -/
theorem general_depletion_spiral_fizzle_tendsto_zero
    {Φ V : ℝ → ℝ} {r₀ epa L_w b₀ : ℝ} {c_burn : ℕ → ℝ}
    (hr₀ : 0 < r₀)
    (hΦ_cont0 : ContinuousAt Φ 0) (hΦ_zero : Φ 0 = 0) (hΦ_nn : ∀ b : ℝ, 0 ≤ b → 0 ≤ Φ b)
    (hV_cont0 : ContinuousAt V 0) (hV_zero_ne : V 0 ≠ 0)
    (hLw_pos : 0 < L_w) (hLw_lt : L_w < 1) (hb₀_nn : 0 ≤ b₀)
    (hburn_nn : ∀ t : ℕ, 0 ≤ c_burn t) :
    let b := generalBudgetTraj Φ L_w b₀ c_burn (fun _ => 0)
    (∀ t : ℕ, b t ≤ (1 - L_w) ^ t * b₀) ∧
    Tendsto b atTop (nhds 0) ∧
    Tendsto (fun t => Φ (b t)) atTop (nhds 0) ∧
    Tendsto (fun t => generalReflectiveDrive Φ epa (b t) / generalReflexDrive V r₀ (b t))
      atTop (nhds 0) := by
  intro b
  have hgeom : ∀ t : ℕ, b t ≤ (1 - L_w) ^ t * b₀ := fun t => by
    induction t with
    | zero => simp [b, generalBudgetTraj]
    | succ k ih =>
      have hbk_nn := generalBudgetTraj_nonneg Φ L_w b₀ c_burn (fun _ => 0) hb₀_nn k
      have hbc_nn := mul_nonneg (hΦ_nn (b k) hbk_nn) (hburn_nn k)
      have h1 : 0 ≤ 1 - L_w := by linarith
      simp only [b, generalBudgetTraj, generalBudgetStep, add_zero]
      refine max_le (mul_nonneg (pow_nonneg h1 _) hb₀_nn) ?_
      rw [pow_succ]; nlinarith
  have hpow0 : Tendsto (fun t : ℕ => (1 - L_w) ^ t * b₀) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const b₀
  have hb0 : Tendsto b atTop (nhds 0) :=
    squeeze_zero (generalBudgetTraj_nonneg Φ L_w b₀ c_burn (fun _ => 0) hb₀_nn) hgeom hpow0
  have hPhi0 : Tendsto (fun t => Φ (b t)) atTop (nhds 0) := hΦ_zero ▸ hΦ_cont0.tendsto.comp hb0
  have hV_lim : Tendsto (fun t => generalReflexDrive V r₀ (b t)) atTop (nhds (r₀ * V 0)) := by
    simpa [generalReflexDrive] using (hV_cont0.tendsto.comp hb0).const_mul r₀
  have hnum0 : Tendsto (fun t => generalReflectiveDrive Φ epa (b t)) atTop (nhds 0) := by
    simpa [generalReflectiveDrive] using hPhi0.mul_const epa
  have hdiv : Tendsto
      (fun t => generalReflectiveDrive Φ epa (b t) / generalReflexDrive V r₀ (b t))
      atTop (nhds (0 / (r₀ * V 0))) := hnum0.div hV_lim (mul_ne_zero hr₀.ne' hV_zero_ne)
  exact ⟨hgeom, hb0, hPhi0, by simpa [zero_div] using hdiv⟩

/-- **General Closed-Loop Endogenous `R`-Pay Cannot Escape the `Ω` Trap.** -/
theorem general_endogenous_R_pay_cannot_escape_omega_trap
    {Φ V : ℝ → ℝ} {r₀ epa b_s bStar L_w b₀ : ℝ} {c_burn D_R : ℕ → ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn V (Set.Icc 0 b_s))
    (hΦ_nn : ∀ b : ℝ, 0 ≤ b → 0 ≤ Φ b)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ V r₀ epa bStar = 0)
    (hLw : 0 ≤ L_w) (hb₀_nn : 0 ≤ b₀) (hb₀_le : b₀ ≤ bStar)
    (hburn_nn : ∀ t : ℕ, 0 ≤ c_burn t) :
    let b := generalClosedLoopBudgetTraj Φ V r₀ epa L_w b₀ c_burn D_R (fun _ => 0)
    ∀ t : ℕ,
      0 ≤ b t ∧ b t ≤ bStar ∧
      ¬ (generalReflexDrive V r₀ (b t) < generalReflectiveDrive Φ epa (b t)) := by
  intro b t
  have hdom_of : ∀ x, 0 ≤ x → x ≤ bStar →
      ¬ (generalReflexDrive V r₀ x < generalReflectiveDrive Φ epa x) := fun x hnn hle =>
    not_lt.mpr ((general_omega_dominates_iff_le_bStar hr₀ hepa hΦ_mono hV_anti hbStar_Ioo hbStar_eq
      ⟨hnn, hle.trans hbStar_Ioo.2.le⟩).1.mpr hle)
  induction t with
  | zero => exact ⟨hb₀_nn, hb₀_le, hdom_of b₀ hb₀_nn hb₀_le⟩
  | succ k ih =>
    rcases ih with ⟨hnn, hle, hnotR⟩
    have hnext_nn : 0 ≤ b (k + 1) := le_max_left _ _
    have hbc_nn := mul_nonneg (hΦ_nn (b k) hnn) (hburn_nn k)
    have hnext_le : b (k + 1) ≤ bStar := by
      refine le_trans ?_ hle
      simp only [b, generalClosedLoopBudgetTraj, generalClosedLoopBudgetStep, if_neg hnotR,
        add_zero, generalBudgetStep]
      exact max_le hnn (by nlinarith)
    exact ⟨hnext_nn, hnext_le, hdom_of _ hnext_nn hnext_le⟩

end GeneralBudgetOmegaTrap

end Relic.TwoTimescaleEDCHysteresis
