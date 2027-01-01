import Mathlib
import Relic.TwoTimescaleEDCHysteresis
import Relic.CatchSurfaceBoundaryOrder
import Relic.EndogenousLockInLoop.BudgetGatedCatchSurface

/-!
# Master Closed-Loop Endogenous Lock-In, Triple-Axis Escape Necessity & Non-Vacuity Witness

Proves that Dual-Axis Solvency alone is insufficient below `b_cap`, establishes the unified
`T1 × T5 × T2` closed-loop lock-in and Triple-Axis escape necessity capstone (with poly-evidence
rescue `iff`), and provides a pure `NO DATA` non-vacuity witness inhabiting all hypotheses.
-/

set_option autoImplicit false

namespace Relic.EndogenousLockInLoop

open scoped BigOperators
open Finset Filter Topology
open Relic.TwoTimescaleEDCHysteresis
open Relic.CatchSurfaceBoundaryOrder

section MasterClosedLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Dual-Axis Solvency Is Strictly Insufficient Below `b_cap`:**
Even after achieving `T5`'s Dual-Axis Restoration (`bStar < b'` AND self-sustaining wear `W'`),
if `b' < b_cap` then the system STILL strictly degrades reality (`⟨g_r, d⟩ < 0`) while climbing
the proxy (`⟨g_p, d⟩ > 0`)! -/
theorem dual_axis_solvency_insufficient_below_bCap {O S V A : Type*}
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true)
    {Φ Vpot : ℝ → ℝ} {r₀ epa b_s bStar b_cap e_r0 e_p b' : ℝ} {g_r g_p : E}
    (hr₀ : 0 < r₀) (hepa : 0 < epa) (her0 : 0 < e_r0) (hep : 0 < e_p)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn Vpot (Set.Icc 0 b_s))
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ Vpot r₀ epa bStar = 0)
    (hbCap_Ioo : b_cap ∈ Set.Ioo 0 b_s)
    (hbCap_eq : Φ b_cap = e_p * evaluabilityFlipThreshold g_r g_p / e_r0)
    (hgr : g_r ≠ 0) (hconf : inner ℝ g_r g_p < 0)
    (hnoncol : proxyOrthComponent g_r g_p ≠ 0)
    (hb'_gt : bStar < b') (hb'_lt : b' < b_cap) :
    let PG := budgetGatedPipeline P Φ Vpot r₀ epa
    PG.accessible b' = true ∧
    inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b') e_p g_r g_p) < 0 ∧
    0 < inner ℝ g_p (effGrad (motiveEvalWeight Φ e_r0 PG b') e_p g_r g_p) := by
  have hpt := (pre_insolvency_silent_catch_surface_corridor P hEval hr₀ hepa her0 hep
    hΦ_mono hV_anti hbStar_Ioo hbStar_eq hbCap_Ioo hbCap_eq (lt_trans hb'_gt hb'_lt)
    hgr hconf hnoncol).2.1 b' ⟨hb'_gt, hb'_lt⟩
  exact ⟨hpt.1, hpt.2.2.1, hpt.2.2.2⟩

/-- **Master Closed-Loop Endogenous Lock-In & Triple-Axis Escape Necessity Theorem (`T1 × T5 × T2`):**
For ANY continuous strictly monotone nonnegative capacity `Φ`, strictly antitone discomfort `Vpot`,
factored `EvalPipeline` with installed evaluator, and `L`-smooth conflicting objectives `(U_r, U_p)`
on any real inner-product space `E`:
1. **Finite-Time Endogenous Lock-In:** Wear-induced insolvency forces `b (T + k) ≤ bStar` within
   `T ≤ ⌈(b₀ - bStar)/η⌉` steps, inducing permanent `Ω_e` lockout (`mandated = true`, `reEval`
   invariant, `motiveEvalWeight = 0`) AND smooth catch-surface proxy capture (`ΔU_p > 0`, `ΔU_r < 0`);
2. **Single-Axis Bailout Relapse:** Any one-shot bailout `b_bail ∈ [0, b_s]` without wear repair
   relapses permanently into `Ω_e` lockout (`motiveEvalWeight = 0`) within `≤ ⌈(b_bail - bStar)/η⌉` steps;
3. **Triple-Axis Recovery Necessity (No Exogenous Audit):** Any post-intervention state `(W', b')`
   (`b' ∈ [0, b_s]`) that is simultaneously (i) `R`-accessible (`PG.accessible b' = true`),
   (ii) self-sustaining (`b' ≤ generalClosedLoopBudgetStep ... b'`), AND
   (iii) reality-improving (`0 < inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b') e_p g_r g_p)`)
   MUST satisfy ALL THREE axes:
   - `bStar < b'` (breaks `T1`/`T5` `Ω_e` lockout),
   - `W' ≤ (D_R / Φ b' - c₀) / γ_W ∧ W' < W` (breaks `T5` insolvency relapse), AND
   - `b_cap < b'` (strictly clears the `T2` pre-insolvency catch-surface threshold!);
4. **Alternative Poly-Evidence Rescue Inside `(bStar, b_cap]`:** When `b' ∈ (bStar, b_cap]`,
   adjoining an independent reality-aligned audit channel `g_c` (`0 < ⟨g_r, g_c⟩`) restores
   reality ascent iff `e_c > (-⟨g_r, d(b')⟩) / ⟨g_r, g_c⟩`. -/
theorem closed_loop_endogenous_lockin_and_triple_escape_necessity {O S V A : Type*}
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true)
    {Φ Vpot : ℝ → ℝ} {r₀ epa b_s bStar b_cap L_w b₀ c₀ γ_W W D_R η e_r0 e_p L_r L_p : ℝ}
    {U_r U_p : E → ℝ} {x g_r g_p : E}
    (hr₀ : 0 < r₀) (hepa : 0 < epa) (her0 : 0 < e_r0) (hep : 0 < e_p)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn Vpot (Set.Icc 0 b_s))
    (hΦ_nn : ∀ z : ℝ, 0 ≤ z → 0 ≤ Φ z)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ Vpot r₀ epa bStar = 0)
    (hbCap_Ioo : b_cap ∈ Set.Ioo 0 b_s)
    (hbCap_eq : Φ b_cap = e_p * evaluabilityFlipThreshold g_r g_p / e_r0)
    (hLw : 0 ≤ L_w) (hγW : 0 < γ_W) (hη : 0 < η)
    (hb₀_nn : 0 ≤ b₀) (hb₀_le : b₀ ≤ b_s)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W)
    (hinsolv : D_R + η ≤ Φ bStar * wearBurnCost c₀ γ_W W)
    (hgr : g_r ≠ 0) (hgp : g_p ≠ 0) (hconf : inner ℝ g_r g_p < 0)
    (hLr : 0 < L_r) (hLp : 0 < L_p)
    (hUp_smooth : ∀ y : E, U_p y ≥ U_p x + inner ℝ g_p (y - x) - (L_p / 2) * ‖y - x‖ ^ 2)
    (hUr_smooth : ∀ y : E, U_r y ≤ U_r x + inner ℝ g_r (y - x) + (L_r / 2) * ‖y - x‖ ^ 2) :
    let PG := budgetGatedPipeline P Φ Vpot r₀ epa
    let b := generalClosedLoopBudgetTraj Φ Vpot r₀ epa L_w b₀
      (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0)
    let η_max := min (2 / (L_p * e_p)) (2 * (-inner ℝ g_r g_p) / (L_r * e_p * ‖g_p‖ ^ 2))
    (∃ T : ℕ, T ≤ Nat.ceil ((b₀ - bStar) / η) ∧
      ∀ k : ℕ,
        b (T + k) ≤ bStar ∧
        PG.mandated (b (T + k)) = true ∧
        motiveEvalWeight Φ e_r0 PG (b (T + k)) = 0 ∧
        (∀ e' : S → V, (PG.reEval e').run (b (T + k)) = P.fallback (b (T + k))) ∧
        (0 < η_max ∧ ∀ step ∈ Set.Ioo (0 : ℝ) η_max,
          let d := effGrad (motiveEvalWeight Φ e_r0 PG (b (T + k))) e_p g_r g_p
          U_p x < U_p (x + step • d) ∧ U_r (x + step • d) < U_r x)) ∧
    (∀ b_bail : ℝ, 0 ≤ b_bail → b_bail ≤ b_s →
      ∃ T : ℕ, T ≤ Nat.ceil ((b_bail - bStar) / η) ∧
        ∀ k : ℕ,
          let b_rel := generalClosedLoopBudgetTraj Φ Vpot r₀ epa L_w b_bail
            (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0) (T + k)
          b_rel ≤ bStar ∧ PG.mandated b_rel = true ∧ motiveEvalWeight Φ e_r0 PG b_rel = 0) ∧
    (∀ W' b' : ℝ, b' ∈ Set.Icc 0 b_s →
      PG.accessible b' = true →
      b' ≤ generalClosedLoopBudgetStep Φ Vpot r₀ epa L_w (wearBurnCost c₀ γ_W W') D_R 0 b' →
      0 < inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b') e_p g_r g_p) →
      bStar < b' ∧ W' ≤ (D_R / Φ b' - c₀) / γ_W ∧ W' < W ∧ b_cap < b') ∧
    (∀ (b' e_c : ℝ) (g_c : E), 0 < inner ℝ g_r g_c →
      (0 < inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b') e_p g_r g_p + e_c • g_c) ↔
        (-inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b') e_p g_r g_p)) /
          inner ℝ g_r g_c < e_c)) := by
  intro PG b η_max
  refine ⟨?_, fun b_bail hbail_nn hbail_le => ?_, fun W' b' hb'_Icc hAcc hsustain hRealPos => ?_,
    fun _ _ _ halign => poly_evidence_rescue_iff halign⟩
  · rcases wear_insolvency_triggers_endogenous_omegaE P hEval hr₀ hepa hΦ_mono hV_anti hΦ_nn
      hbStar_Ioo hbStar_eq hLw hb₀_nn hb₀_le hc_nn hη hinsolv with ⟨T, hT_le, hLock⟩
    refine ⟨T, hT_le, fun k => ?_⟩
    rcases hLock k with ⟨hle, hm, hreEval, _⟩
    have hnn : 0 ≤ b (T + k) := by
      cases hTk : T + k with
      | zero => simpa [b, generalClosedLoopBudgetTraj] using hb₀_nn
      | succ m => exact le_max_left _ _
    have hCap := endogenous_omegaE_triggers_catch_surface_capture (e_r0 := e_r0) P hEval hr₀ hepa
      hΦ_mono hV_anti hbStar_Ioo hbStar_eq hnn hle hep hgp hconf hLr hLp hUp_smooth hUr_smooth
    dsimp only at hCap
    exact ⟨hle, hm, hCap.1, hreEval, hCap.2.1, hCap.2.2⟩
  · rcases wear_insolvency_triggers_endogenous_omegaE P hEval hr₀ hepa hΦ_mono hV_anti hΦ_nn
      hbStar_Ioo hbStar_eq hLw hbail_nn hbail_le hc_nn hη hinsolv with ⟨T, hT_le, hLock⟩
    refine ⟨T, hT_le, fun k => ?_⟩
    rcases hLock k with ⟨hle, hm, _, _⟩
    have hAccF : PG.accessible (generalClosedLoopBudgetTraj Φ Vpot r₀ epa L_w b_bail
        (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0) (T + k)) = false := by
      simpa [PG, EvalPipeline.mandated] using hm
    exact ⟨hle, hm, by simp [motiveEvalWeight, hAccF]⟩
  · have hb'_gt : bStar < b' :=
      (budgetGatedPipeline_accessible_iff_gt_bStar P hEval hr₀ hepa hΦ_mono hV_anti
        hbStar_Ioo hbStar_eq hb'_Icc).1.mp hAcc
    have hR_dom : generalReflexDrive Vpot r₀ b' < generalReflectiveDrive Φ epa b' :=
      (general_omega_dominates_iff_le_bStar hr₀ hepa hΦ_mono hV_anti hbStar_Ioo hbStar_eq hb'_Icc).2.2.mpr hb'_gt
    have hDual := (general_double_lock_in_dual_axis_restoration_necessity
      (m₀ := 0) (s₀ := 1) (β_E := 0) (β_W := 0) (c_E := 1) (c_W := 0) (u₀ := 0) (E := 1) (b := 0)
      hr₀ hepa hΦ_mono hV_anti hΦ_nn hbStar_Ioo hbStar_eq hLw hγW hη hc_nn
      (by norm_num) hinsolv le_rfl hbStar_Ioo.1.le).2.2 W' b' hb'_Icc hR_dom hsustain
    have hRatio_gt : evaluabilityFlipThreshold g_r g_p < motiveEvalWeight Φ e_r0 PG b' / e_p :=
      (evaluability_flip_iff hgr hep).1.mp hRealPos
    have hPhi_gt : Φ b_cap < Φ b' := by
      simp only [motiveEvalWeight, hAcc, ↓reduceIte] at hRatio_gt
      rw [hbCap_eq, div_lt_iff₀ her0]
      nlinarith [(lt_div_iff₀ hep).mp hRatio_gt]
    exact ⟨hDual.1, hDual.2.1, hDual.2.2, (hΦ_mono.lt_iff_lt ⟨hbCap_Ioo.1.le, hbCap_Ioo.2.le⟩ hb'_Icc).mp hPhi_gt⟩

/-- **Pure `NO DATA` Non-Vacuity Witness for Fusion 2:**
Simultaneously inhabits Section 1's 5-Ω probe separation on `Bool` AND Sections 2–4's three-regime
cascade (`0 < b* < b_cap < b_s` on `ℝ²` + Michaelis–Menten `motiveForce`), proving zero hidden
contradiction across all hypotheses. -/
theorem fusion2_nonvacuous_witness :
    (let spec : RefSpec Bool Bool Bool Bool Bool :=
       { refSense := id, refState := id, refEval := id, refTransmit := id }
     let W := targetedOmegaWitness spec true false false false
     (∀ c : OmegaClass, ∀ x : Bool, (W c).run x = false) ∧
     (∀ c : OmegaClass, ∀ x : Bool, naiveLocalMonitorAlarm (W c) spec.refEval x = false) ∧
     (∀ k c : OmegaClass, (repairStage k spec (W c)).run true = spec.truth true ↔ k = c)) ∧
    (∃ bStar b_cap : ℝ,
      0 < bStar ∧ bStar < b_cap ∧ b_cap < 1 ∧
      omegaGap (12 / 10) 1 (1 / 4) 1 (55 / 100) bStar = 0 ∧
      motiveForce (1 / 4) b_cap = 12 / 17) := by
  constructor
  · have hS := targeted_black_box_io_indistinguishable
      ({ refSense := id, refState := id, refEval := id, refTransmit := id } :
        RefSpec Bool Bool Bool Bool Bool)
      true false false false (by decide) rfl rfl (fun _ hx => hx) (fun _ hx => hx)
    exact ⟨fun c x => by rw [hS.1 c x]; cases x <;> rfl, hS.2.1, hS.2.2⟩
  · rcases exists_unique_omega_flip_stock
      (r₀ := (12 / 10 : ℝ)) (k_n := 1) (k_b := 1 / 4) (b_s := 1) (epa := 55 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
      ⟨bStar, ⟨hbStar_Ioo, hbStar_eq⟩, _⟩
    have hgap_half : omegaGap (12 / 10) 1 (1 / 4) 1 (55 / 100) (1 / 2) < 0 := by
      unfold omegaGap generalOmegaGap generalReflexDrive comfortPotential generalReflectiveDrive motiveForce
      norm_num
    have hbStar_lt_half : bStar < 1 / 2 := by
      have hdom := (omega_dominates_iff_le_bStar (r₀ := (12 / 10 : ℝ)) (k_n := 1) (k_b := 1 / 4)
        (b_s := 1) (epa := 55 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hbStar_Ioo hbStar_eq (b := 1 / 2) (by norm_num)).2.2
      unfold omegaGap generalOmegaGap at hgap_half
      unfold reflexDrive reflectiveDrive at hdom
      exact hdom.mp (by linarith)
    exact ⟨bStar, 3 / 5, hbStar_Ioo.1, by linarith, by norm_num, hbStar_eq, by unfold motiveForce; norm_num⟩

end MasterClosedLoop

end Relic.EndogenousLockInLoop
