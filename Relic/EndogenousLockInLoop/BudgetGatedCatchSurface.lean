import Mathlib
import Relic.TwoTimescaleEDCHysteresis
import Relic.CatchSurfaceBoundaryOrder
import Relic.EndogenousLockInLoop.PipelineProbeComplexity

/-!
# Budget-Gated `EvalPipeline`, Wear-Induced `Ω_e` Lockout & Pre-Insolvency Silent Catch-Surface Corridor

Wires `T1` (`EvalPipeline`) into `T5` (`TwoTimescaleEDCHysteresis`) and `T2`
(`CatchSurfaceBoundaryOrder`): endogenous drive-comparison gating, wear-induced finite-time `Ω_e`
lockout, unique pre-insolvency proxy-capture stock `b_cap` (with Michaelis–Menten closed form),
the silent catch-surface corridor `(b*, b_cap)`, and smooth catch-surface capture under lockout.
-/

set_option autoImplicit false

namespace Relic.EndogenousLockInLoop

open scoped BigOperators
open Finset Filter Topology
open Relic.TwoTimescaleEDCHysteresis
open Relic.CatchSurfaceBoundaryOrder

section BudgetGatedPipeline

/-- Endogenous drive-comparison gate from `TwoTimescaleEDCHysteresis` (`T5`):
open (`true`) iff reflective drive `Φ(b)·epa` strictly exceeds reflex drive `r₀·V(b)`. -/
noncomputable def generalBudgetGate (Φ V : ℝ → ℝ) (r₀ epa : ℝ) (b : ℝ) : Bool := by
  classical
  exact decide (generalReflexDrive V r₀ b < generalReflectiveDrive Φ epa b)

/-- `EvalPipeline` whose gate is endogenously governed by `T5`'s budget/drive threshold. -/
noncomputable def budgetGatedPipeline {O S V A : Type*}
    (P : EvalPipeline ℝ O S V A) (Φ Vpot : ℝ → ℝ) (r₀ epa : ℝ) : EvalPipeline ℝ O S V A :=
  { P with gate := generalBudgetGate Φ Vpot r₀ epa }

theorem evalVerdict_eq_none_iff_mandated {X O S V A : Type*}
    (P : EvalPipeline X O S V A) (x : X) :
    P.evalVerdict x = none ↔ P.mandated x = true := by
  cases hE : P.eval with
  | none => simp [EvalPipeline.evalVerdict, EvalPipeline.mandated, EvalPipeline.accessible, hE]
  | some e => cases hG : P.gate x <;> simp [EvalPipeline.evalVerdict, EvalPipeline.mandated, EvalPipeline.accessible, hE, hG]

theorem reEval_invariant_of_mandated {X O S V A : Type*}
    (P : EvalPipeline X O S V A) (e' : S → V) (x : X) (hm : P.mandated x = true) :
    (P.reEval e').run x = P.fallback x ∧ (P.reEval e').run x = P.run x := by
  have hm' : (P.reEval e').mandated x = true := by
    cases hE : P.eval <;> simp [EvalPipeline.reEval, EvalPipeline.mandated, EvalPipeline.accessible, hE] at hm ⊢
    exact hm
  have h1 := (evalVerdict_eq_none_iff_mandated (P.reEval e') x).2 hm'
  have h2 := (evalVerdict_eq_none_iff_mandated P x).2 hm
  simp [EvalPipeline.run, h1, h2]; rfl

theorem streamingGateStep_preserves_mandated {X O S V A : Type*}
    (P : EvalPipeline X O S V A) (editRule : X → V → Bool) (x : X)
    (hm : P.mandated x = true) :
    (P.streamingGateStep editRule).mandated x = true := by
  have hnone := (evalVerdict_eq_none_iff_mandated P x).2 hm
  cases hE : P.eval with
  | none => simp [EvalPipeline.streamingGateStep, EvalPipeline.mandated, EvalPipeline.accessible, hE]
  | some e =>
    have hGf : P.gate x = false := by
      cases hG : P.gate x
      · rfl
      · simp [EvalPipeline.mandated, EvalPipeline.accessible, hE, hG] at hm
    simp [EvalPipeline.streamingGateStep, EvalPipeline.mandated, EvalPipeline.accessible, hE, hnone, hGf]

/-- **Endogenous `R`/`Ω` Partition Equivalence (`T1 × T5`):**
For any pipeline with an installed evaluator (`P.eval.isSome = true`) governed by `T5`'s general
strictly monotone `Φ` and strictly antitone `Vpot` on `[0, b_s]`, accessibility is EXACTLY
`bStar < b` and mandate (`Ω_e`) is EXACTLY `b ≤ bStar`. -/
theorem budgetGatedPipeline_accessible_iff_gt_bStar {O S V A : Type*}
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true)
    {Φ Vpot : ℝ → ℝ} {r₀ epa b_s bStar b : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn Vpot (Set.Icc 0 b_s))
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ Vpot r₀ epa bStar = 0)
    (hb : b ∈ Set.Icc 0 b_s) :
    ((budgetGatedPipeline P Φ Vpot r₀ epa).accessible b = true ↔ bStar < b) ∧
    ((budgetGatedPipeline P Φ Vpot r₀ epa).mandated b = true ↔ b ≤ bStar) := by
  have hdom := general_omega_dominates_iff_le_bStar hr₀ hepa hΦ_mono hV_anti hbStar_Ioo hbStar_eq hb
  have hAcc : (budgetGatedPipeline P Φ Vpot r₀ epa).accessible b = true ↔ bStar < b := by
    simp only [budgetGatedPipeline, EvalPipeline.accessible, hEval, Bool.true_and,
      generalBudgetGate, decide_eq_true_eq]
    exact hdom.2.2
  exact ⟨hAcc, by simp only [EvalPipeline.mandated, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hAcc, not_lt]⟩

/-- **Wear-Induced Insolvency Forces Permanent Endogenous `Ω_e` Lockout (`T1 × T5`):**
Combining `TwoTimescaleEDCHysteresis.general_single_axis_budget_bailout_relapses_without_wear_repair`
with `budgetGatedPipeline`: once wear breaches the solvency ceiling by margin `η > 0`, ANY initial
stock `b₀ ∈ [0, b_s]` is forced into `Ω_e` within `T ≤ ⌈(b₀ - b*)/η⌉` steps and remains permanently
mandated thereafter, rendering every R-confined evaluator edit `reEval e'` and every verdict-driven
`streamingGateStep` powerless. -/
theorem wear_insolvency_triggers_endogenous_omegaE {O S V A : Type*}
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true)
    {Φ Vpot : ℝ → ℝ} {r₀ epa b_s bStar L_w b₀ c₀ γ_W W D_R η : ℝ}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn Vpot (Set.Icc 0 b_s))
    (hΦ_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Φ x)
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ Vpot r₀ epa bStar = 0)
    (hLw : 0 ≤ L_w) (hb₀_nn : 0 ≤ b₀) (hb₀_le : b₀ ≤ b_s)
    (hc_nn : 0 ≤ wearBurnCost c₀ γ_W W) (hη : 0 < η)
    (hinsolv : D_R + η ≤ Φ bStar * wearBurnCost c₀ γ_W W) :
    let b := generalClosedLoopBudgetTraj Φ Vpot r₀ epa L_w b₀
      (fun _ => wearBurnCost c₀ γ_W W) (fun _ => D_R) (fun _ => 0)
    let PG := budgetGatedPipeline P Φ Vpot r₀ epa
    ∃ T : ℕ, T ≤ Nat.ceil ((b₀ - bStar) / η) ∧
      ∀ k : ℕ,
        b (T + k) ≤ bStar ∧
        PG.mandated (b (T + k)) = true ∧
        (∀ e' : S → V, (PG.reEval e').run (b (T + k)) = P.fallback (b (T + k))) ∧
        (∀ editRule : ℝ → V → Bool, (PG.streamingGateStep editRule).mandated (b (T + k)) = true) := by
  intro b PG
  rcases general_single_axis_budget_bailout_relapses_without_wear_repair hr₀ hepa hΦ_mono hV_anti
    hΦ_nn hbStar_Ioo hbStar_eq hLw hb₀_nn hb₀_le hc_nn hη hinsolv with ⟨T, hT_le, hrel⟩
  refine ⟨T, hT_le, fun k => ?_⟩
  have hle : b (T + k) ≤ bStar := (hrel k).1
  have hnn : 0 ≤ b (T + k) := by
    cases hTk : T + k with
    | zero => simpa [b, generalClosedLoopBudgetTraj] using hb₀_nn
    | succ m => exact le_max_left _ _
  have hm : PG.mandated (b (T + k)) = true :=
    (budgetGatedPipeline_accessible_iff_gt_bStar P hEval hr₀ hepa hΦ_mono hV_anti
      hbStar_Ioo hbStar_eq ⟨hnn, le_trans hle hbStar_Ioo.2.le⟩).2.mpr hle
  exact ⟨hle, hm, fun e' => (reEval_invariant_of_mandated PG e' (b (T + k)) hm).1,
    fun editRule => streamingGateStep_preserves_mandated PG editRule (b (T + k)) hm⟩

end BudgetGatedPipeline

section PreInsolvencyCatchSurface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Motive-force-coupled reality evaluability weight: `e_r0 · Φ(b)` while the pipeline is in `R`
(`P.accessible b = true`), collapsing discontinuously to `0` upon `Ω_e` lockout (`accessible = false`). -/
def motiveEvalWeight {O S V A : Type*} (Φ : ℝ → ℝ) (e_r0 : ℝ)
    (P : EvalPipeline ℝ O S V A) (b : ℝ) : ℝ :=
  if P.accessible b then e_r0 * Φ b else 0

/-- **Existence & Uniqueness of Pre-Insolvency Proxy-Capture Capacity `b_cap` (`T5 × T2`):**
For ANY continuous strictly monotone capacity `Φ` on `[0, b_s]` with
`Φ 0 < e_p · ρ* / e_r0 < Φ b_s`, there exists a UNIQUE `b_cap ∈ (0, b_s)` solving
`Φ(b_cap) = e_p · ρ* / e_r0`, partitioning `[0, b_s]` cleanly into Mesa Catch-Surface
(`b < b_cap`) vs. Basin (`b > b_cap`). -/
theorem exists_unique_pre_insolvency_capture_stock {Φ : ℝ → ℝ} {b_s e_r0 e_p : ℝ} {g_r g_p : E}
    (hbs : 0 < b_s) (her0 : 0 < e_r0) (hep : 0 < e_p)
    (hΦ_cont : ContinuousOn Φ (Set.Icc 0 b_s))
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hlow : Φ 0 < e_p * evaluabilityFlipThreshold g_r g_p / e_r0)
    (hhigh : e_p * evaluabilityFlipThreshold g_r g_p / e_r0 < Φ b_s) :
    ∃! b_cap : ℝ, b_cap ∈ Set.Ioo 0 b_s ∧
      Φ b_cap = e_p * evaluabilityFlipThreshold g_r g_p / e_r0 ∧
      ∀ b ∈ Set.Icc 0 b_s,
        ((e_r0 * Φ b) / e_p < evaluabilityFlipThreshold g_r g_p ↔ b < b_cap) ∧
        (evaluabilityFlipThreshold g_r g_p < (e_r0 * Φ b) / e_p ↔ b_cap < b) := by
  set θ : ℝ := e_p * evaluabilityFlipThreshold g_r g_p / e_r0
  rcases intermediate_value_Icc hbs.le hΦ_cont ⟨hlow.le, hhigh.le⟩ with ⟨b_cap, hb_Icc, hb_eq⟩
  have hb_pos : 0 < b_cap := lt_of_le_of_ne hb_Icc.1 fun h0 => by rw [← h0] at hb_eq; linarith
  have hb_lt : b_cap < b_s := lt_of_le_of_ne hb_Icc.2 fun hs => by rw [hs] at hb_eq; linarith
  have hiff : ∀ b ∈ Set.Icc 0 b_s,
      ((e_r0 * Φ b) / e_p < evaluabilityFlipThreshold g_r g_p ↔ b < b_cap) ∧
      (evaluabilityFlipThreshold g_r g_p < (e_r0 * Φ b) / e_p ↔ b_cap < b) := fun b hb => by
    have hlt_iff : Φ b < θ ↔ b < b_cap := by rw [← hb_eq]; exact hΦ_mono.lt_iff_lt hb hb_Icc
    have hgt_iff : θ < Φ b ↔ b_cap < b := by rw [← hb_eq]; exact hΦ_mono.lt_iff_lt hb_Icc hb
    have hscale_lt : (e_r0 * Φ b) / e_p < evaluabilityFlipThreshold g_r g_p ↔ Φ b < θ := by
      dsimp only [θ]; rw [div_lt_iff₀ hep, lt_div_iff₀ her0]; constructor <;> intro h <;> nlinarith
    have hscale_gt : evaluabilityFlipThreshold g_r g_p < (e_r0 * Φ b) / e_p ↔ θ < Φ b := by
      dsimp only [θ]; rw [lt_div_iff₀ hep, div_lt_iff₀ her0]; constructor <;> intro h <;> nlinarith
    exact ⟨hscale_lt.trans hlt_iff, hscale_gt.trans hgt_iff⟩
  refine ⟨b_cap, ⟨⟨hb_pos, hb_lt⟩, hb_eq, hiff⟩, ?_⟩
  rintro b' ⟨hb'_Ioo, hb'_eq, _⟩
  exact hΦ_mono.injOn ⟨hb'_Ioo.1.le, hb'_Ioo.2.le⟩ hb_Icc (hb'_eq.trans hb_eq.symm)

/-- Closed-form pre-insolvency proxy-capture stock for `T5`'s Michaelis–Menten motive force
`Φ(b) = b / (b + k_b)`: `b_cap = k_b · θ / (1 - θ)` where `θ = e_p · ρ* / e_r0`. -/
noncomputable def captureStockMM (k_b e_r0 e_p : ℝ) (g_r g_p : E) : ℝ :=
  let θ := e_p * evaluabilityFlipThreshold g_r g_p / e_r0
  k_b * θ / (1 - θ)

/-- Exact closed-form equivalence for `motiveForce k_b`:
`motiveForce k_b (captureStockMM k_b e_r0 e_p g_r g_p) = θ`, and for every `b ≥ 0`,
`motiveForce k_b b < θ ↔ b < captureStockMM ...`! -/
theorem motiveForce_capture_stock_closed_form {k_b e_r0 e_p : ℝ} {g_r g_p : E}
    (hkb : 0 < k_b)
    (hθ_pos : 0 < e_p * evaluabilityFlipThreshold g_r g_p / e_r0)
    (hθ_lt : e_p * evaluabilityFlipThreshold g_r g_p / e_r0 < 1) :
    let θ := e_p * evaluabilityFlipThreshold g_r g_p / e_r0
    let b_cap := captureStockMM k_b e_r0 e_p g_r g_p
    0 < b_cap ∧
    motiveForce k_b b_cap = θ ∧
    ∀ b : ℝ, 0 ≤ b →
      (motiveForce k_b b < θ ↔ b < b_cap) ∧
      (θ < motiveForce k_b b ↔ b_cap < b) := by
  intro θ b_cap
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hb_eq : b_cap = k_b * θ / (1 - θ) := rfl
  have hden : b_cap + k_b = k_b / (1 - θ) := by rw [hb_eq]; field_simp [h1m.ne']; ring
  have hval : motiveForce k_b b_cap = θ := by unfold motiveForce; rw [hden, hb_eq]; field_simp [h1m.ne', hkb.ne']
  refine ⟨by rw [hb_eq]; exact div_pos (mul_pos hkb hθ_pos) h1m, hval, fun b hb => ?_⟩
  have hbk_pos : 0 < b + k_b := by linarith
  exact ⟨by unfold motiveForce; rw [div_lt_iff₀ hbk_pos, hb_eq, lt_div_iff₀ h1m]; constructor <;> intro h <;> nlinarith,
    by unfold motiveForce; rw [lt_div_iff₀ hbk_pos, hb_eq, div_lt_iff₀ h1m]; constructor <;> intro h <;> nlinarith⟩

/-- **Pre-Insolvency Silent Catch-Surface Corridor Theorem (`T1 × T5 × T2` Emergent Law):**
Whenever `bStar < b_cap` (with `b_cap ∈ (0, b_s)` solving `Φ(b_cap) = e_p · ρ* / e_r0`), the
corridor `(bStar, b_cap)` is strictly non-empty (`0 < b_cap - bStar`), and for EVERY stock
`b ∈ Set.Ioo bStar b_cap`:
1. The system is **STILL formally in `R`** (`PG.accessible b = true`, `PG.mandated b = false`);
2. YET motive-force decay has ALREADY driven `e_r(b) / e_p < ρ*`, so active optimization along
   `effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p` **strictly degrades reality (`< 0`)**
   while **strictly climbing the proxy (`> 0`)**!
Conversely, for any `b ∈ (b_cap, b_s]` below the proxy ceiling `ρ_p`, BOTH reality and proxy
strictly improve (Mutual-Improvement Basin). -/
theorem pre_insolvency_silent_catch_surface_corridor {O S V A : Type*}
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true)
    {Φ Vpot : ℝ → ℝ} {r₀ epa b_s bStar b_cap e_r0 e_p : ℝ} {g_r g_p : E}
    (hr₀ : 0 < r₀) (hepa : 0 < epa) (her0 : 0 < e_r0) (hep : 0 < e_p)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn Vpot (Set.Icc 0 b_s))
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ Vpot r₀ epa bStar = 0)
    (hbCap_Ioo : b_cap ∈ Set.Ioo 0 b_s)
    (hbCap_eq : Φ b_cap = e_p * evaluabilityFlipThreshold g_r g_p / e_r0)
    (hCorridor : bStar < b_cap)
    (hgr : g_r ≠ 0) (hconf : inner ℝ g_r g_p < 0)
    (hnoncol : proxyOrthComponent g_r g_p ≠ 0) :
    let PG := budgetGatedPipeline P Φ Vpot r₀ epa
    0 < b_cap - bStar ∧
    (∀ b ∈ Set.Ioo bStar b_cap,
      PG.accessible b = true ∧
      PG.mandated b = false ∧
      inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p) < 0 ∧
      0 < inner ℝ g_p (effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p)) ∧
    (∀ b ∈ Set.Ioc b_cap b_s,
      (e_r0 * Φ b) / e_p < proxyCeilingThreshold g_r g_p →
      PG.accessible b = true ∧
      0 < inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p) ∧
      0 < inner ℝ g_p (effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p)) := by
  intro PG
  have hPD := evaluability_phase_diagram_gap hgr hconf hnoncol
  dsimp only at hPD
  refine ⟨sub_pos.mpr hCorridor, fun b hb => ?_, fun b hb hCeil => ?_⟩
  · have hb_Icc : b ∈ Set.Icc 0 b_s := ⟨le_trans hbStar_Ioo.1.le hb.1.le, le_trans hb.2.le hbCap_Ioo.2.le⟩
    have hAcc : PG.accessible b = true :=
      (budgetGatedPipeline_accessible_iff_gt_bStar P hEval hr₀ hepa hΦ_mono hV_anti
        hbStar_Ioo hbStar_eq hb_Icc).1.mpr hb.1
    have hPhi_lt : Φ b < Φ b_cap := hΦ_mono hb_Icc ⟨hbCap_Ioo.1.le, hbCap_Ioo.2.le⟩ hb.2
    have hRatio_lt : motiveEvalWeight Φ e_r0 PG b / e_p < evaluabilityFlipThreshold g_r g_p := by
      simp only [motiveEvalWeight, hAcc, ↓reduceIte]; rw [hbCap_eq] at hPhi_lt; rw [div_lt_iff₀ hep]
      have hmul := (lt_div_iff₀ her0).mp (by simpa [mul_comm] using hPhi_lt : Φ b < e_p * evaluabilityFlipThreshold g_r g_p / e_r0)
      nlinarith
    have hMesa := hPD.2.2.2.2.2 (motiveEvalWeight Φ e_r0 PG b) e_p hep hRatio_lt
    exact ⟨hAcc, by simp [EvalPipeline.mandated, hAcc], hMesa.1, hMesa.2⟩
  · have hb_Icc : b ∈ Set.Icc 0 b_s := ⟨le_trans hbCap_Ioo.1.le hb.1.le, hb.2⟩
    have hAcc : PG.accessible b = true :=
      (budgetGatedPipeline_accessible_iff_gt_bStar P hEval hr₀ hepa hΦ_mono hV_anti
        hbStar_Ioo hbStar_eq hb_Icc).1.mpr (lt_trans hCorridor hb.1)
    have hPhi_gt : Φ b_cap < Φ b := hΦ_mono ⟨hbCap_Ioo.1.le, hbCap_Ioo.2.le⟩ hb_Icc hb.1
    have hRatio_gt : evaluabilityFlipThreshold g_r g_p < motiveEvalWeight Φ e_r0 PG b / e_p := by
      simp only [motiveEvalWeight, hAcc, ↓reduceIte]; rw [hbCap_eq] at hPhi_gt; rw [lt_div_iff₀ hep]
      have hmul := (div_lt_iff₀ her0).mp hPhi_gt; nlinarith
    have hBasin := hPD.2.2.2.1 (motiveEvalWeight Φ e_r0 PG b) e_p hep hRatio_gt
      (by simpa [motiveEvalWeight, hAcc] using hCeil)
    exact ⟨hAcc, hBasin.1, hBasin.2⟩

/-- **Endogenous `Ω_e` Lockout Triggers Full Smooth Catch-Surface Capture (`T1 × T5 × T2`):**
Whenever `b ∈ [0, bStar]` under `budgetGatedPipeline`, `motiveEvalWeight = 0` identically, and for
ANY `L_r, L_p`-smooth conflicting objectives `(U_r, U_p)` on `E`, EVERY step in `T2`'s explicit
corridor `(0, η_max)` strictly climbs proxy `U_p` while strictly degrading reality `U_r`. -/
theorem endogenous_omegaE_triggers_catch_surface_capture {O S V A : Type*}
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true)
    {Φ Vpot : ℝ → ℝ} {r₀ epa b_s bStar b e_r0 e_p L_r L_p : ℝ}
    {U_r U_p : E → ℝ} {x g_r g_p : E}
    (hr₀ : 0 < r₀) (hepa : 0 < epa)
    (hΦ_mono : StrictMonoOn Φ (Set.Icc 0 b_s))
    (hV_anti : StrictAntiOn Vpot (Set.Icc 0 b_s))
    (hbStar_Ioo : bStar ∈ Set.Ioo 0 b_s)
    (hbStar_eq : generalOmegaGap Φ Vpot r₀ epa bStar = 0)
    (hb_nn : 0 ≤ b) (hb_le : b ≤ bStar)
    (hep : 0 < e_p) (hgp : g_p ≠ 0) (hconf : inner ℝ g_r g_p < 0)
    (hLr : 0 < L_r) (hLp : 0 < L_p)
    (hUp_smooth : ∀ y : E, U_p y ≥ U_p x + inner ℝ g_p (y - x) - (L_p / 2) * ‖y - x‖ ^ 2)
    (hUr_smooth : ∀ y : E, U_r y ≤ U_r x + inner ℝ g_r (y - x) + (L_r / 2) * ‖y - x‖ ^ 2) :
    let PG := budgetGatedPipeline P Φ Vpot r₀ epa
    let d := effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p
    let η_max := min (2 / (L_p * e_p)) (2 * (-inner ℝ g_r g_p) / (L_r * e_p * ‖g_p‖ ^ 2))
    motiveEvalWeight Φ e_r0 PG b = 0 ∧
    0 < η_max ∧
    ∀ η ∈ Set.Ioo (0 : ℝ) η_max, U_p x < U_p (x + η • d) ∧ U_r (x + η • d) < U_r x := by
  intro PG d η_max
  have hm : PG.mandated b = true :=
    (budgetGatedPipeline_accessible_iff_gt_bStar P hEval hr₀ hepa hΦ_mono hV_anti
      hbStar_Ioo hbStar_eq ⟨hb_nn, le_trans hb_le hbStar_Ioo.2.le⟩).2.mpr hb_le
  have hAccF : PG.accessible b = false := by cases hA : PG.accessible b <;> simp [EvalPipeline.mandated, hA] at hm ⊢
  have he0 : motiveEvalWeight Φ e_r0 PG b = 0 := by simp [motiveEvalWeight, hAccF]
  have hSmooth := catch_surface_smooth_explicit_step_corridor hep hgp hconf hLr hLp hUp_smooth hUr_smooth
  dsimp only at hSmooth
  exact ⟨he0, hSmooth.1, fun η hη => by rw [show d = effGrad 0 e_p g_r g_p by dsimp only [d]; rw [he0]]; exact hSmooth.2 η hη⟩

end PreInsolvencyCatchSurface

end Relic.EndogenousLockInLoop
