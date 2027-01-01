import Mathlib
import Relic.Foundations.DecisionTopologyBifurcationCore
import Relic.Foundations.ControlFlipLaw
import Relic.TwoTimescaleEDCHysteresis.WearAndTerrain

/-!
# Two-Timescale EDC Hysteresis — Escape-Route Atrophy, Co-Option & Irreversible Hysteresis

Section 2 of `TwoTimescaleEDCHysteresis`: affine escape-route margin, switch-differential atrophy,
irreversible wear hysteresis after cue restoration, co-option blocking positive cue recovery,
general normed-space Lipschitz restorative overshoot, and bridges to `DecisionTopologyBifurcation`
and `ControlFlipLaw`.
-/

set_option autoImplicit false

namespace Relic.TwoTimescaleEDCHysteresis

open scoped BigOperators
open Finset Filter Topology Metric
open Relic.Foundations.OverlapGraphAndSeparationWall
open Relic.Foundations.DecisionNerveCore
open Relic.Foundations.MarginBallCore
open Relic.Foundations.OverlapGraphAndSeparationWall
open Relic.Foundations.DecisionTopologyBifurcationCore
open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw
open Relic.Foundations.ControlFlipLaw

section EscapeAtrophyAndHysteresis

/-- Affine-in-cue escape-route margin with barrier shift (`c_E, c_W`) and switch-differential
atrophy (`β_E, β_W`). -/
def escapeMarginAffine (m₀ s₀ β_E β_W c_E c_W u₀ u E W : ℝ) : ℝ :=
  (s₀ - β_E * E - β_W * W) * (u - u₀) + (m₀ - c_E * E - c_W * W)

/-- Effective switch differential `∂M_esc / ∂u = s₀ - β_E E - β_W W`. -/
def switchDifferential (s₀ β_E β_W E W : ℝ) : ℝ :=
  s₀ - β_E * E - β_W * W

theorem escape_switch_differential_exact (m₀ s₀ β_E β_W c_E c_W u₀ u E W : ℝ) :
    HasDerivAt (fun x => escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ x E W)
      (switchDifferential s₀ β_E β_W E W) u := by
  unfold escapeMarginAffine switchDifferential
  simpa using (((hasDerivAt_id u).sub_const u₀).const_mul (s₀ - β_E * E - β_W * W)).add_const
    (m₀ - c_E * E - c_W * W)

/-- **Finite-Time Escape-Fold Crossing & Irreversible Wear Hysteresis:**
After `N > m₀ / (c_W δ_W)` incumbent traversals, the baseline escape margin at `u₀` turns negative
and stays negative after arbitrary `K` steps of quiescent terrain relaxation. -/
theorem irreversible_wear_hysteresis_after_cue_restore
    (p : EDCWearParams) (st₀ : EDCWearState) (fb : ℕ → ℝ)
    {m₀ s₀ β_E β_W c_E c_W u₀ : ℝ} {N : ℕ}
    (hEeq : p.Eeq = 0) (hE₀ : 0 ≤ st₀.terrain) (hW₀ : 0 ≤ st₀.wear)
    (hα : 0 ≤ p.alphaE) (hγ : p.gammaE ≤ 1)
    (hcE : 0 ≤ c_E) (hcW : 0 ≤ c_W)
    (hcross : m₀ < (N : ℝ) * (c_W * p.deltaW)) :
    let stN := edcWearTraj p st₀ (fun _ => true) fb N
    escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u₀ stN.terrain stN.wear < 0 ∧
    ∀ K : ℕ,
      escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u₀
        (quiescentTraj p stN K).terrain (quiescentTraj p stN K).wear < 0 := by
  intro stN
  have hcnt : ∀ n : ℕ, incumbentCount (fun _ => true) n = n := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp [incumbentCount, ih]
  have hWN : stN.wear = st₀.wear + (N : ℝ) * p.deltaW := by
    simpa [hcnt N] using wear_eq_init_add_mul_count p st₀ (fun _ => true) fb N
  have hEN : 0 ≤ stN.terrain :=
    hEeq ▸ terrain_ge_Eeq_of_nonneg p st₀ (fun _ => true) fb (by linarith) hα hγ N
  have hneg_of : ∀ E : ℝ, 0 ≤ E →
      escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u₀ E stN.wear < 0 := fun E hE => by
    unfold escapeMarginAffine
    have := mul_nonneg hcE hE; have := mul_nonneg hcW hW₀
    rw [hWN]; simp only [sub_self, mul_zero, zero_add]; nlinarith
  refine ⟨hneg_of _ hEN, fun K => ?_⟩
  rw [(quiescentTraj_evalMem_and_wear p stN K).2]
  exact hneg_of _ (hEeq ▸ terrain_ge_Eeq_of_nonneg p stN (fun _ => false) (fun _ => 0)
    (by linarith) hα hγ K)

/-- **Exact Hysteresis Restorative-Push Lower Bound & Atrophy Amplification.** -/
theorem hysteresis_restorative_push_lower_bound
    {m₀ s₀ β_E β_W c_E c_W u₀ u_rest E W : ℝ}
    (hbarrier : m₀ < c_E * E + c_W * W)
    (hs_pos : 0 < switchDifferential s₀ β_E β_W E W) :
    escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u₀ E W < 0 ∧
    (0 < escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u_rest E W →
      (c_E * E + c_W * W - m₀) / switchDifferential s₀ β_E β_W E W < u_rest - u₀) ∧
    (switchDifferential s₀ β_E β_W E W < s₀ →
      (c_E * E + c_W * W - m₀) / s₀ <
        (c_E * E + c_W * W - m₀) / switchDifferential s₀ β_E β_W E W) :=
  ⟨by unfold escapeMarginAffine; linarith,
   fun hrec => by
     unfold escapeMarginAffine at hrec; unfold switchDifferential at hs_pos ⊢
     rw [div_lt_iff₀ hs_pos]; linarith,
   fun hatrophy => div_lt_div_of_pos_left (sub_pos.mpr hbarrier) hs_pos hatrophy⟩

/-- **Co-Option / Anti-Escape Blocks ALL Positive Cue Recovery.** -/
theorem cooption_blocks_all_positive_cue_recovery
    {m₀ s₀ β_E β_W c_E c_W u₀ E W : ℝ}
    (hbarrier : m₀ < c_E * E + c_W * W)
    (hcoopt : switchDifferential s₀ β_E β_W E W ≤ 0) :
    ∀ u_rest : ℝ, u₀ ≤ u_rest →
      escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u_rest E W ≤
        escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u₀ E W ∧
      escapeMarginAffine m₀ s₀ β_E β_W c_E c_W u₀ u_rest E W < 0 := fun u_rest hu => by
  unfold escapeMarginAffine; unfold switchDifferential at hcoopt
  have := mul_nonpos_of_nonpos_of_nonneg hcoopt (sub_nonneg.mpr hu)
  exact ⟨by linarith, by linarith⟩

/-- **General Normed-Space Lipschitz Restorative Overshoot Bound.** -/
theorem lipschitz_hysteresis_overshoot_bound {X : Type*} [NormedAddCommGroup X]
    {M : X → ℝ} {L_u : ℝ} {x₀ x_rest : X}
    (hLu : 0 < L_u)
    (hLip : ∀ x y : X, |M x - M y| ≤ L_u * ‖x - y‖)
    (hneg : M x₀ < 0) (hrec : 0 < M x_rest) :
    0 < (-M x₀) / L_u ∧ (-M x₀) / L_u < ‖x_rest - x₀‖ :=
  ⟨div_pos (neg_pos.mpr hneg) hLu,
   (div_lt_iff₀ hLu).mpr (by linarith [le_abs_self (M x_rest - M x₀), hLip x_rest x₀])⟩

/-- Direct bridge to `DecisionTopologyBifurcation.safe_trajectory_corridor`. -/
theorem edc_safe_sedimentation_corridor
    {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : ℝ → I → X → ℝ} {D : ℝ → X → Y} {K : Set X} {C : BallCover X Y I}
    {S : Finset I} (hS : S.Nonempty)
    {L L_E L_W v_E v_W t₀ : ℝ} (hL : 0 ≤ L) (hRate : 0 < L_E * v_E + L_W * v_W)
    (hcov : K ⊆ ⋃ i ∈ S, Metric.closedBall (C.center i) (C.radius i))
    (hLip : ∀ i ∈ S, ∀ x y : X, |M t₀ i x - M t₀ i y| ≤ L * ‖x - y‖)
    (hD : ∀ t : ℝ, ∀ i ∈ S, ∀ x : X, 0 < M t i x → D t x = C.label i)
    (hSedDrift : ∀ t : ℝ, ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      |M t i x - M t₀ i x| ≤ (L_E * v_E + L_W * v_W) * |t - t₀|) :
    ∀ t : ℝ, |t - t₀| < coverStabilityRadius (M t₀) L C S hS / (L_E * v_E + L_W * v_W) →
      (∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i), 0 < M t i x) ∧
      IsCertifiedCover (D t) K S C ∧
      (∀ x ∈ K, D t x = D t₀ x) ∧
      (∀ {i j : I}, CoverWalk C S i j → ∀ {x₁ x₂ : X},
        x₁ ∈ Metric.closedBall (C.center i) (C.radius i) →
        x₂ ∈ Metric.closedBall (C.center j) (C.radius j) →
        JoinedIn (decisionCell (D t) (C.label i)) x₁ x₂) ∧
      (∀ (y : Y) (W : Finset I), W ⊆ S → (∀ i ∈ W, C.label i ≠ y) →
        ∀ (φ : X → ℝ), Continuous φ → ∀ {r : ℝ} {x₁ x₂ : X},
          φ x₁ < r → r < φ x₂ →
          (∀ x ∈ K, φ x = r → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i)) →
          ¬ JoinedIn (decisionCell (D t) y ∩ K) x₁ x₂) :=
  safe_trajectory_corridor hS hL hRate hcov hLip hD hSedDrift

/-- Direct bridge to `DecisionTopologyBifurcation.island_disappearance_requires_margin_zero`. -/
theorem edc_escape_extinction_hits_margin_zero
    {X : Type*} [TopologicalSpace X]
    {M_esc : X → ℝ → ℝ → ℝ} {E_tr W_tr : ℝ → ℝ} {K : Set X} {a b : ℝ}
    (hab : a < b) (hK_comp : IsCompact K)
    (hCont : ContinuousOn (fun p : ℝ × X => M_esc p.2 (E_tr p.1) (W_tr p.1)) (Set.Icc a b ×ˢ K))
    (ha : ∃ x ∈ K, 0 < M_esc x (E_tr a) (W_tr a))
    (hb : ∀ x ∈ K, M_esc x (E_tr b) (W_tr b) < 0) :
    ∃ tStar ∈ Set.Ioo a b, ∃ xStar ∈ K,
      M_esc xStar (E_tr tStar) (W_tr tStar) = 0 ∧
      (∀ t ∈ Set.Ioc tStar b, ∀ x ∈ K, M_esc x (E_tr t) (W_tr t) < 0) ∧
      (∀ t ∈ Set.Icc tStar b, ∀ x ∈ K, M_esc x (E_tr t) (W_tr t) ≤ 0) :=
  island_disappearance_requires_margin_zero
    (M := fun t x => M_esc x (E_tr t) (W_tr t)) hab hK_comp hCont ha hb

/-- Direct bridge to `DecisionTopologyBifurcation.compact_island_birth_morse_criticality`. -/
theorem edc_escape_rebirth_requires_morse_fold
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M_esc : X → ℝ → ℝ → ℝ} {E_tr W_tr : ℝ → ℝ} {K : Set X} {a b : ℝ}
    (hab : a < b) (hK_comp : IsCompact K)
    (hCont : ContinuousOn (fun p : ℝ × X => M_esc p.2 (E_tr p.1) (W_tr p.1)) (Set.Icc a b ×ˢ K))
    (ha : ∀ x ∈ K, M_esc x (E_tr a) (W_tr a) < 0)
    (hb : ∃ x ∈ K, 0 < M_esc x (E_tr b) (W_tr b))
    (hbdy : ∀ t ∈ Set.Icc a b, ∀ x ∈ frontier K, M_esc x (E_tr t) (W_tr t) < 0) :
    ∃ tStar ∈ Set.Ioo a b, ∃ xStar ∈ interior K,
      M_esc xStar (E_tr tStar) (W_tr tStar) = 0 ∧
      (∀ t ∈ Set.Icc a tStar, ∀ x ∈ K, M_esc x (E_tr t) (W_tr t) ≤ 0) ∧
      (∀ L : X →L[ℝ] ℝ, HasFDerivAt (fun x => M_esc x (E_tr tStar) (W_tr tStar)) L xStar → L = 0) ∧
      (∀ d_t : ℝ, HasDerivAt (fun t => M_esc xStar (E_tr t) (W_tr t)) d_t tStar → 0 ≤ d_t) :=
  compact_island_birth_morse_criticality
    (M := fun t x => M_esc x (E_tr t) (W_tr t)) hab hK_comp hCont ha hb hbdy

/-- Direct bridge to `DecisionTopologyBifurcation.linear_readout_no_interior_island_birth`. -/
theorem edc_linear_escape_no_interior_rebirth
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : ℝ → V} {bias : ℝ → ℝ} {K : Set V} {a b : ℝ}
    (hab : a < b) (hK_comp : IsCompact K)
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hb_cont : ContinuousOn bias (Set.Icc a b))
    (hw_ne : ∀ t ∈ Set.Ioo a b, w t ≠ 0)
    (ha : ∀ x ∈ K, inner ℝ (w a) x + bias a < 0)
    (hb : ∃ x ∈ K, 0 < inner ℝ (w b) x + bias b) :
    ¬ (∀ t ∈ Set.Icc a b, ∀ x ∈ frontier K, inner ℝ (w t) x + bias t < 0) :=
  linear_readout_no_interior_island_birth hab hK_comp hw_cont hb_cont hw_ne ha hb

/-- Direct bridge to `ControlFlipLaw.cancellation_injection_exact`. -/
theorem edc_cancellation_wear_shrinks_flipRadius
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ} {i₁ i₂ : ι} {c ε : ℝ}
    (hM : 0 < fanMargin s f) (hc : 0 < c)
    (h1 : i₁ ∉ s) (h2 : i₂ ∉ s) (hne : i₁ ≠ i₂)
    (hε_gt : flipRadius (insert i₁ (insert i₂ s))
        (fun i => if i = i₁ then c else if i = i₂ then -c else f i) < ε)
    (hε_lt : ε < flipRadius s f) :
    let s' := insert i₁ (insert i₂ s)
    let f' := fun i => if i = i₁ then c else if i = i₂ then -c else f i
    fanMargin s' f' = fanMargin s f ∧
    kappa s' f' = kappa s f + 2 * c / fanMargin s f ∧
    flipRadius s' f' < flipRadius s f ∧
    (∀ δ : ι → ℝ, AdmissibleRel s f ε δ → 0 < fanMargin s (fun i => f i + δ i)) ∧
    fanMargin s' (fun i => f' i + adversarialPert f' ε i) < 0 := by
  intro s' f'
  rcases cancellation_injection_exact (g := f') h1 h2 hne hc hM (by simp [f']) (by simp [f', hne.symm])
    (fun i hi => by simp [f', show i ≠ i₁ from fun h => h1 (h ▸ hi), show i ≠ i₂ from fun h => h2 (h ▸ hi)]) with
    ⟨hMeq, _, _, _, hkeq, hrlt⟩
  exact ⟨hMeq, hkeq, hrlt, fun δ hadm => no_flip_of_lt_flipRadius hM hε_lt hadm,
    (adversary_flips_of_gt_flipRadius (by linarith) hε_gt).2⟩

end EscapeAtrophyAndHysteresis

end Relic.TwoTimescaleEDCHysteresis
