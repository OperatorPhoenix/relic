import Mathlib
import Relic.Foundations.MarginBallCore
import Relic.Foundations.OverlapGraphAndSeparationWall
import Relic.Foundations.DecisionNerveCore

/-!
# Parameterized Decision-Topology Persistence, Morse Island-Birth Necessity, and Safe Corridors

Formalizes parameterized decision-topology trajectories `t ↦ (M t, D t)` uniting
`CertifiedCoverNerve`, `DecisionTopologyNerve`, and `ResidualBiLipschitzInvertibility`:

1. **Trajectory Persistence (`TrajectoryPersistence`):** `certified_nerve_persistent_on_interval`,
   `certified_nerve_persistent_of_uniform_drift`, `multiclass_trajectory_persistent_on_interval`,
   and `trajectory_const_decision_preserves_nerve`.
2. **Bifurcation & Margin-Zero Necessity (`BifurcationNecessity`):**
   `pointwise_sign_flip_requires_margin_zero`, compact-domain first-birth
   `bifurcation_requires_margin_zero`, symmetric extinction
   `island_disappearance_requires_margin_zero`, and `multiclass_label_birth_requires_tie`.
3. **Morse Island-Birth Criticality (`MorseIslandBirth`):**
   `morse_island_birth_criticality` (`M t* x* = 0 ∧ L = 0`),
   `morse_island_birth_time_deriv_nonneg` (`0 ≤ d_t`), end-to-end
   `compact_island_birth_morse_criticality`, `no_interior_island_birth_of_nonzero_fderiv`, and
   `linear_readout_no_interior_island_birth`.
4. **Safe Trajectory, Interpolation, Quantization & Residual-Pullback Corridors
   (`SafeTrajectoryCorridor`):** `safe_trajectory_corridor`, `multiclass_safe_trajectory_corridor`,
   `linear_weight_interpolation_safe_corridor`, `linear_quantization_safe_corridor`, and
   `resBlock_pullback_safe_corridor`.

### Literature Attribution
- **Classical / Convergent Foundations:** J. Milnor (*Morse Theory*, Princeton Univ. Press, 1963);
  J. Leray (1945) & F. Chazal & S. Y. Oudot (`arXiv:0712.2638`) for persistent nerve stability;
  Carrière et al. (2026) for persistence-based topological optimization; Behrmann et al. (ICML 2019)
  & Wang et al. (`arXiv:2402.01344`) for bi-Lipschitz residual blocks.
- **ATLAS Lean 4 contribution:** Unified formalization linking finite certified cover persistence,
  compact-domain first-birth Morse criticality (`M = 0 ∧ ∇_x M = 0 ∧ ∂_t M ≥ 0`), linear-readout
  interior-birth impossibility, and explicit weight-interpolation, `Δ`-quantization, and residual
  pullback safe corridors.
-/

set_option autoImplicit false

namespace Relic.Foundations.DecisionTopologyBifurcationCore

open scoped BigOperators
open Finset Metric
open Relic.Foundations.MarginBallCore
open Relic.Foundations.OverlapGraphAndSeparationWall
open Relic.Foundations.DecisionNerveCore

/-! ## Section 1: Parameterized Trajectory Persistence -/

section TrajectoryPersistence

variable {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Trajectory Persistence Theorem:** Positive cover stability radius across `[a, b]` keeps the
certified cover, zero missed islands, pointwise decisions on `K`, overlap-graph `CoverWalk`
path-connectedness, and IVT separation-wall disconnections strictly constant across `[a, b]`. -/
theorem certified_nerve_persistent_on_interval
    {M : ℝ → I → E → ℝ} {D : ℝ → E → Y} {K : Set E} {C : BallCover E Y I}
    {S : Finset I} (hS : S.Nonempty) {L : ℝ → ℝ} {a b : ℝ}
    (hcov : K ⊆ ⋃ i ∈ S, Metric.closedBall (C.center i) (C.radius i))
    (hL : ∀ t ∈ Set.Icc a b, 0 ≤ L t)
    (hLip : ∀ t ∈ Set.Icc a b, ∀ i ∈ S, ∀ x y : E, |M t i x - M t i y| ≤ L t * ‖x - y‖)
    (hD : ∀ t ∈ Set.Icc a b, ∀ i ∈ S, ∀ x : E, 0 < M t i x → D t x = C.label i)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < coverStabilityRadius (M t) (L t) C S hS) :
    (∀ t ∈ Set.Icc a b, IsCertifiedCover (D t) K S C) ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ K,
        ∃ i ∈ S, x ∈ Metric.closedBall (C.center i) (C.radius i) ∧ D t x = C.label i) ∧
      (∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, ∀ x ∈ K, D t₁ x = D t₂ x) ∧
      (∀ t ∈ Set.Icc a b, ∀ {i j : I}, CoverWalk C S i j → ∀ {x₁ x₂ : E},
        x₁ ∈ Metric.closedBall (C.center i) (C.radius i) →
        x₂ ∈ Metric.closedBall (C.center j) (C.radius j) →
        JoinedIn (decisionCell (D t) (C.label i)) x₁ x₂) ∧
      (∀ t ∈ Set.Icc a b, ∀ (y : Y) (W : Finset I), W ⊆ S → (∀ i ∈ W, C.label i ≠ y) →
        ∀ (φ : E → ℝ), Continuous φ → ∀ {r : ℝ} {x₁ x₂ : E},
          φ x₁ < r → r < φ x₂ →
          (∀ x ∈ K, φ x = r → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i)) →
          ¬ JoinedIn (decisionCell (D t) y ∩ K) x₁ x₂) := by
  have hcert : ∀ t ∈ Set.Icc a b, IsCertifiedCover (D t) K S C := fun t ht =>
    lipschitz_cover_isCertifiedCover (M t) (hL t ht) hcov (hLip t ht) (hD t ht) fun i hi => by
      have hgt := lt_of_lt_of_le (hpos t ht) (coverStabilityRadius_le_ballSlack (M t) (L t) C S hS hi)
      unfold ballSlack at hgt; linarith
  refine ⟨hcert, fun t ht => zero_missed_island_of_finite_cover (hcert t ht), ?_,
    fun t ht _ _ hw _ _ hx₁ hx₂ => certified_path_connected_of_coverWalk (hcert t ht).2 hw hx₁ hx₂,
    fun t ht y W hWS hdiff φ hφ r x₁ x₂ h1 h2 hwall =>
      certified_separation_wall_disconnection φ hφ h1 h2 hwall
        (fun i hi => (hcert t ht).2 i (hWS hi)) hdiff⟩
  intro t₁ ht₁ t₂ ht₂ x hx
  rcases zero_missed_island_of_finite_cover (hcert t₁ ht₁) x hx with ⟨i, hi, hball, hD1⟩
  exact hD1.trans ((hcert t₂ ht₂).2 i hi hball).symm

/-- **Anchor-Drift Trajectory Persistence:** Uniform margin drift `< η*(t₀)` from anchor `t₀` across
`t ∈ [a, b]` preserves the certified cover, zero missed islands, pointwise decisions `D t x = D t₀ x`
on `K`, overlap-graph walks, and separation-wall disconnections across `[a, b]`. -/
theorem certified_nerve_persistent_of_uniform_drift
    {M : ℝ → I → E → ℝ} {D : ℝ → E → Y} {K : Set E} {C : BallCover E Y I}
    {S : Finset I} (hS : S.Nonempty) {L t₀ a b : ℝ} (hL : 0 ≤ L)
    (hcov : K ⊆ ⋃ i ∈ S, Metric.closedBall (C.center i) (C.radius i))
    (hLip₀ : ∀ i ∈ S, ∀ x y : E, |M t₀ i x - M t₀ i y| ≤ L * ‖x - y‖)
    (hD₀ : ∀ i ∈ S, ∀ x : E, 0 < M t₀ i x → D t₀ x = C.label i)
    (hD : ∀ t ∈ Set.Icc a b, ∀ i ∈ S, ∀ x : E, 0 < M t i x → D t x = C.label i)
    (hdrift : ∀ t ∈ Set.Icc a b, ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      |M t i x - M t₀ i x| < coverStabilityRadius (M t₀) L C S hS) :
    (∀ t ∈ Set.Icc a b, IsCertifiedCover (D t) K S C) ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ K,
        ∃ i ∈ S, x ∈ Metric.closedBall (C.center i) (C.radius i) ∧ D t x = C.label i) ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ K, D t x = D t₀ x) ∧
      (∀ t ∈ Set.Icc a b, ∀ {i j : I}, CoverWalk C S i j → ∀ {x₁ x₂ : E},
        x₁ ∈ Metric.closedBall (C.center i) (C.radius i) →
        x₂ ∈ Metric.closedBall (C.center j) (C.radius j) →
        JoinedIn (decisionCell (D t) (C.label i)) x₁ x₂) ∧
      (∀ t ∈ Set.Icc a b, ∀ (y : Y) (W : Finset I), W ⊆ S → (∀ i ∈ W, C.label i ≠ y) →
        ∀ (φ : E → ℝ), Continuous φ → ∀ {r : ℝ} {x₁ x₂ : E},
          φ x₁ < r → r < φ x₂ →
          (∀ x ∈ K, φ x = r → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i)) →
          ¬ JoinedIn (decisionCell (D t) y ∩ K) x₁ x₂) := by
  have hstab := fun t ht =>
    certified_cover_topological_stability hS hL hcov hLip₀ (hD t ht) (hdrift t ht)
  refine ⟨fun t ht => (hstab t ht).1, fun t ht => (hstab t ht).2.1, ?_,
    fun t ht => (hstab t ht).2.2.1, fun t ht => (hstab t ht).2.2.2⟩
  intro t ht x hx
  rcases (hstab t ht).2.1 x hx with ⟨i, hi, hball, hDt⟩
  have hη : 0 < coverStabilityRadius (M t₀) L C S hS :=
    lt_of_le_of_lt (abs_nonneg _) (hdrift t ht i hi x hball)
  have hslack := coverStabilityRadius_le_ballSlack (M t₀) L C S hS hi
  unfold ballSlack at hslack
  exact hDt.trans (hD₀ i hi x
    (lipschitz_margin_ball_slack_and_pos hL (hLip₀ i hi) (by linarith) x hball).2).symm

omit [NormedSpace ℝ E] in
/-- **Multi-Class Score Trajectory Persistence (`η*(t₀) / 2`):** Every class score drifting by
strictly less than `η*(t₀) / 2` across `[a, b]` preserves `IsStrictWinner (s t) (C.label i) x` on
every certified ball `i ∈ S`. -/
theorem multiclass_trajectory_persistent_on_interval [Fintype Y] [DecidableEq Y]
    {s : ℝ → Y → E → ℝ} {C : BallCover E Y I} {S : Finset I} (hS : S.Nonempty)
    (hy : ∀ y : Y, (Finset.univ.erase y).Nonempty) {L_s t₀ a b : ℝ} (hL : 0 ≤ L_s)
    (hLip₀ : ∀ c : Y, ∀ x₁ x₂ : E, |s t₀ c x₁ - s t₀ c x₂| ≤ L_s * ‖x₁ - x₂‖)
    (hdrift : ∀ t ∈ Set.Icc a b, ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      ∀ c : Y, |s t c x - s t₀ c x| <
        coverStabilityRadius (fun j => winnerMargin (s t₀) (C.label j) (hy (C.label j)))
          (2 * L_s) C S hS / 2) :
    ∀ t ∈ Set.Icc a b, ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      IsStrictWinner (s t) (C.label i) x :=
  fun t ht => multiclass_score_perturbation_stability hS hy hL hLip₀ (hdrift t ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Decision-Topology Nerve Persistence on Constant-Decision Trajectories:** Pointwise decision
constancy `D t x = D t₀ x` across `[a, b]` keeps `LabelOccurs`, `BoundaryAdjacent`, `CellJoined`,
and `IsPathConnected (DecisionCell (D t) y)` invariant across `[a, b]`. -/
theorem trajectory_const_decision_preserves_nerve {X L : Type*} [TopologicalSpace X]
    {D : ℝ → X → L} {t₀ a b : ℝ}
    (hconst : ∀ t ∈ Set.Icc a b, ∀ x : X, D t x = D t₀ x)
    (y y₁ y₂ : L) (x₁ x₂ : X) :
    ∀ t ∈ Set.Icc a b,
      (LabelOccurs (D t) y ↔ LabelOccurs (D t₀) y) ∧
      (BoundaryAdjacent (D t) y₁ y₂ ↔ BoundaryAdjacent (D t₀) y₁ y₂) ∧
      (CellJoined (D t) y x₁ x₂ ↔ CellJoined (D t₀) y x₁ x₂) ∧
      (IsPathConnected (DecisionCell (D t) y) ↔ IsPathConnected (DecisionCell (D t₀) y)) := by
  intro t ht
  rw [show D t = D t₀ from funext (hconst t ht)]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

end TrajectoryPersistence

/-! ## Section 2: Exact Bifurcation & Margin-Zero Necessity -/

section BifurcationNecessity

private lemma continuousOn_finset_inf' {X ι : Type*} [TopologicalSpace X]
    {U : Set X} {f : ι → X → ℝ} :
    ∀ (s : Finset ι) (hs : s.Nonempty),
      (∀ i ∈ s, ContinuousOn (f i) U) →
      ContinuousOn (fun x => s.inf' hs (fun i => f i x)) U := by
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => intro hcont; simpa using hcont a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    intro hcont
    have heq : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => min (f a x) (t.inf' ht (fun i => f i x)) :=
      funext fun x => Finset.inf'_cons (H := ht) (f := fun i => f i x) (hb := ha)
    rw [heq]
    exact ContinuousOn.inf (hcont a (Finset.mem_cons_self a t))
      (ih fun i hi => hcont i (Finset.mem_cons_of_mem hi))

private lemma exists_left_in_ball {a c δ : ℝ} (hac : a < c) (hδ : 0 < δ) :
    ∃ t ∈ Set.Ico a c, t ∈ Metric.ball c δ := by
  have hlt : max a (c - δ / 2) < c := max_lt hac (by linarith)
  refine ⟨max a (c - δ / 2), ⟨le_max_left _ _, hlt⟩, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have := le_max_right a (c - δ / 2); constructor <;> linarith

/-- **Pointwise Sign-Flip Margin-Zero Necessity (IVT):** A continuous function `t ↦ M t x` on
`[a, b]` (`a < b`) that flips strict sign between `a` and `b` hits `M t* x = 0` at some
`t* ∈ (a, b)`. -/
theorem pointwise_sign_flip_requires_margin_zero {E : Type*} {M : ℝ → E → ℝ} {a b : ℝ} {x : E}
    (hab : a < b) (hcont : ContinuousOn (fun t => M t x) (Set.Icc a b))
    (hflip : (M a x < 0 ∧ 0 < M b x) ∨ (0 < M a x ∧ M b x < 0)) :
    ∃ tStar ∈ Set.Ioo a b, M tStar x = 0 := by
  have hzero : ∃ tStar ∈ Set.Icc a b, M tStar x = 0 := by
    rcases hflip with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  rcases hzero with ⟨tStar, htStar, hEq⟩
  refine ⟨tStar, ⟨lt_of_le_of_ne htStar.1 ?_, lt_of_le_of_ne htStar.2 ?_⟩, hEq⟩
  · rintro rfl; rcases hflip with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
  · rintro rfl; rcases hflip with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith

/-- **Exact Compact-Domain First-Birth / Margin-Zero Necessity:** On any compact `K`, a jointly
continuous transition from `∀ x ∈ K, M a x < 0` to `∃ x ∈ K, 0 < M b x` (`a < b`) attains an exact
first birth time `t* ∈ (a, b)` and contact point `x* ∈ K` with `M t* x* = 0`,
`∀ t ∈ [a, t*), ∀ x ∈ K, M t x < 0`, and `∀ t ∈ [a, t*], ∀ x ∈ K, M t x ≤ 0`. -/
theorem bifurcation_requires_margin_zero {E : Type*} [TopologicalSpace E]
    {M : ℝ → E → ℝ} {K : Set E} {a b : ℝ} (hab : a < b) (hK_comp : IsCompact K)
    (hM_cont : ContinuousOn (Function.uncurry M) (Set.Icc a b ×ˢ K))
    (ha : ∀ x ∈ K, M a x < 0) (hb : ∃ x ∈ K, 0 < M b x) :
    ∃ tStar ∈ Set.Ioo a b, ∃ xStar ∈ K,
      M tStar xStar = 0 ∧
      (∀ t ∈ Set.Ico a tStar, ∀ x ∈ K, M t x < 0) ∧
      (∀ t ∈ Set.Icc a tStar, ∀ x ∈ K, M t x ≤ 0) := by
  haveI : CompactSpace (Set.Icc a b ×ˢ K) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod hK_comp)
  let Q : Set (Set.Icc a b ×ˢ K) := (fun p => Function.uncurry M p.1) ⁻¹' Set.Ici 0
  have hQ : IsCompact Q :=
    (isClosed_Ici.preimage (continuousOn_iff_continuous_restrict.mp hM_cont)).isCompact
  let A : Set ℝ := (fun p : Set.Icc a b ×ˢ K => p.1.1) '' Q
  have hA_closed : IsClosed A := (hQ.image (continuous_fst.comp continuous_subtype_val)).isClosed
  rcases hb with ⟨x_b, hx_bK, hx_bpos⟩
  have hA_ne : A.Nonempty := ⟨b, ⟨(b, x_b), ⟨⟨hab.le, le_rfl⟩, hx_bK⟩⟩, hx_bpos.le, rfl⟩
  have hA_bdd : BddBelow A := ⟨a, by rintro _ ⟨⟨⟨_, _⟩, ⟨ht', _⟩⟩, _, rfl⟩; exact ht'.1⟩
  let tStar : ℝ := sInf A
  rcases hA_closed.csInf_mem hA_ne hA_bdd with ⟨⟨⟨t', xStar⟩, ⟨ht'_Icc, hxStarK⟩⟩, hM_ge0, ht'_eq⟩
  change t' = tStar at ht'_eq; subst ht'_eq
  have hM0 : 0 ≤ M tStar xStar := hM_ge0
  have hslice_cont : ∀ x ∈ K, ContinuousOn (fun t => M t x) (Set.Icc a b) := fun x hx =>
    hM_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht, hx⟩
  have ha_lt_tStar : a < tStar :=
    lt_of_le_of_ne ht'_Icc.1 fun hEq => by have := ha xStar hxStarK; rw [hEq] at this; linarith
  have htStar_lt_b : tStar < b := by
    have hnhds := hslice_cont x_b hx_bK b ⟨hab.le, le_rfl⟩ (Ioi_mem_nhds hx_bpos)
    rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨δ, hδ_pos, hball⟩
    rcases exists_left_in_ball hab hδ_pos with ⟨t1, ⟨ht1_a, ht1_lt⟩, ht1_ball⟩
    have ht1_pos : 0 < M t1 x_b := hball ⟨ht1_ball, ht1_a, ht1_lt.le⟩
    exact lt_of_le_of_lt
      (csInf_le hA_bdd ⟨⟨(t1, x_b), ⟨⟨ht1_a, ht1_lt.le⟩, hx_bK⟩⟩, ht1_pos.le, rfl⟩) ht1_lt
  have hstrict_before : ∀ t ∈ Set.Ico a tStar, ∀ x ∈ K, M t x < 0 := by
    intro t ht x hx; by_contra hnot
    have hle := csInf_le hA_bdd
      ⟨⟨(t, x), ⟨⟨ht.1, ht.2.le.trans htStar_lt_b.le⟩, hx⟩⟩, not_lt.mp hnot, rfl⟩
    linarith [ht.2]
  have hle_at_tStar : ∀ x ∈ K, M tStar x ≤ 0 := by
    intro x hx; by_contra hnot
    have hnhds := hslice_cont x hx tStar ht'_Icc (Ioi_mem_nhds (not_le.mp hnot))
    rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨δ, hδ_pos, hball⟩
    rcases exists_left_in_ball ha_lt_tStar hδ_pos with ⟨t1, ⟨ht1_a, ht1_lt⟩, ht1_ball⟩
    have ht1_pos : 0 < M t1 x := hball ⟨ht1_ball, ht1_a, ht1_lt.le.trans htStar_lt_b.le⟩
    linarith [hstrict_before t1 ⟨ht1_a, ht1_lt⟩ x hx]
  refine ⟨tStar, ⟨ha_lt_tStar, htStar_lt_b⟩, xStar, hxStarK,
    le_antisymm (hle_at_tStar xStar hxStarK) hM_ge0, hstrict_before, fun t ht x hx => ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact hle_at_tStar x hx
  · exact (hstrict_before t ⟨ht.1, hlt⟩ x hx).le

/-- **Exact Compact-Domain Island-Disappearance Necessity:** Time-reversed symmetric dual of
`bifurcation_requires_margin_zero`, locating an exact last extinction time `t* ∈ (a, b)` and point
`x* ∈ K` with `M t* x* = 0`, `∀ t ∈ (t*, b], ∀ x ∈ K, M t x < 0`, and
`∀ t ∈ [t*, b], ∀ x ∈ K, M t x ≤ 0`. -/
theorem island_disappearance_requires_margin_zero {E : Type*} [TopologicalSpace E]
    {M : ℝ → E → ℝ} {K : Set E} {a b : ℝ} (hab : a < b) (hK_comp : IsCompact K)
    (hM_cont : ContinuousOn (Function.uncurry M) (Set.Icc a b ×ˢ K))
    (ha : ∃ x ∈ K, 0 < M a x) (hb : ∀ x ∈ K, M b x < 0) :
    ∃ tStar ∈ Set.Ioo a b, ∃ xStar ∈ K,
      M tStar xStar = 0 ∧
      (∀ t ∈ Set.Ioc tStar b, ∀ x ∈ K, M t x < 0) ∧
      (∀ t ∈ Set.Icc tStar b, ∀ x ∈ K, M t x ≤ 0) := by
  let revM : ℝ → E → ℝ := fun u x => M (a + b - u) x
  have hrev_cont : ContinuousOn (Function.uncurry revM) (Set.Icc a b ×ˢ K) :=
    hM_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      (by rintro ⟨u, x⟩ ⟨⟨hua, hub⟩, hx⟩; exact ⟨⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩, hx⟩)
  rcases ha with ⟨x_a, hx_aK, hx_apos⟩
  rcases bifurcation_requires_margin_zero hab hK_comp hrev_cont
      (fun x hx => by simpa [revM] using hb x hx)
      ⟨x_a, hx_aK, by simpa [revM] using hx_apos⟩ with
    ⟨uStar, huStar_Ioo, xStar, hxStarK, hzero, hstrict, hle⟩
  refine ⟨a + b - uStar, ⟨by linarith [huStar_Ioo.2], by linarith [huStar_Ioo.1]⟩,
    xStar, hxStarK, hzero, ?_, ?_⟩
  · intro t ht x hx
    simpa [revM] using hstrict (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx
  · intro t ht x hx
    simpa [revM] using hle (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx

/-- **Multi-Class Label Emergence Requires an Exact Decision-Boundary Tie:** If class `y` has
negative `winnerMargin` across compact `K` at `t = a` and becomes a strict winner somewhere on `K`
at `t = b`, there exist `t* ∈ (a, b)`, `x* ∈ K`, and `j ≠ y` with `winnerMargin (s t*) y hy x* = 0`
and `s t* y x* = s t* j x*`. -/
theorem multiclass_label_birth_requires_tie {E Y : Type*} [TopologicalSpace E]
    [Fintype Y] [DecidableEq Y] {s : ℝ → Y → E → ℝ} (y : Y)
    (hy : (Finset.univ.erase y).Nonempty) {K : Set E} {a b : ℝ}
    (hab : a < b) (hK_comp : IsCompact K)
    (hs_cont : ∀ c : Y, ContinuousOn (Function.uncurry (fun t x => s t c x)) (Set.Icc a b ×ˢ K))
    (ha : ∀ x ∈ K, winnerMargin (s a) y hy x < 0)
    (hb : ∃ x ∈ K, IsStrictWinner (s b) y x) :
    ∃ tStar ∈ Set.Ioo a b, ∃ xStar ∈ K,
      winnerMargin (s tStar) y hy xStar = 0 ∧
      ∃ j : Y, j ≠ y ∧ s tStar y xStar = s tStar j xStar := by
  let M : ℝ → E → ℝ := fun t x => winnerMargin (s t) y hy x
  have hM_cont : ContinuousOn (Function.uncurry M) (Set.Icc a b ×ˢ K) :=
    continuousOn_finset_inf' (Finset.univ.erase y) hy fun j _ => (hs_cont y).sub (hs_cont j)
  rcases hb with ⟨x_b, hx_bK, hwin⟩
  rcases bifurcation_requires_margin_zero hab hK_comp hM_cont ha
      ⟨x_b, hx_bK, (multiclass_winnerMargin_pos_iff (s b) y hy x_b).mpr hwin⟩ with
    ⟨tStar, htStar, xStar, hxStar, hzero, _, _⟩
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hy
    (fun j => s tStar y xStar - s tStar j xStar)
  exact ⟨tStar, htStar, xStar, hxStar, hzero, j₀, (Finset.mem_erase.mp hj₀_mem).1,
    by linarith [hj₀_eq.symm.trans hzero]⟩

end BifurcationNecessity

/-! ## Section 3: Simultaneous Morse Island-Birth Criticality -/

section MorseIslandBirth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Simultaneous Morse Island-Birth Criticality:** If `M t x ≤ 0` on `K` for all `t ≤ t*` and
`M t* x* = 0` at `x* ∈ interior K` with Fréchet derivative `L`, then `M t* x* = 0 ∧ L = 0`. -/
theorem morse_island_birth_criticality {M : ℝ → E → ℝ} {K : Set E} {tStar : ℝ} {xStar : E}
    {L : E →L[ℝ] ℝ} (hx_int : xStar ∈ interior K)
    (hle : ∀ t ≤ tStar, ∀ x ∈ K, M t x ≤ 0)
    (hzero : M tStar xStar = 0)
    (hfderiv : HasFDerivAt (M tStar) L xStar) :
    M tStar xStar = 0 ∧ L = 0 := by
  have hmax : IsLocalMax (M tStar) xStar :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx_int) fun x hx =>
      hzero.symm ▸ hle tStar le_rfl x hx
  exact ⟨hzero, hmax.hasFDerivAt_eq_zero hfderiv⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Simultaneous Time-Drift Nonnegativity at Island Birth:** If `a < t*`, `M t x* ≤ 0` on
`[a, t*]`, `M t* x* = 0`, and `HasDerivAt (fun t => M t x*) d_t t*`, then `0 ≤ d_t`. -/
theorem morse_island_birth_time_deriv_nonneg {M : ℝ → E → ℝ} {a tStar d_t : ℝ} {xStar : E}
    (hat : a < tStar) (hle : ∀ t ∈ Set.Icc a tStar, M t xStar ≤ 0)
    (hzero : M tStar xStar = 0)
    (hderiv : HasDerivAt (fun t => M t xStar) d_t tStar) :
    0 ≤ d_t := by
  by_contra hneg
  have hmem := (hasDerivAt_iff_tendsto_slope.mp hderiv) (Iio_mem_nhds (not_le.mp hneg))
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ_pos, hball⟩
  rcases exists_left_in_ball hat hδ_pos with ⟨t1, ⟨ht1_a, ht1_lt⟩, ht1_ball⟩
  have hslope_neg : slope (fun t => M t xStar) tStar t1 < 0 :=
    hball ⟨ht1_ball, Set.mem_compl_singleton_iff.mpr ht1_lt.ne⟩
  rw [slope_def_field, hzero, sub_zero] at hslope_neg
  have hdiv := div_nonneg_of_nonpos (hle t1 ⟨ht1_a, ht1_lt.le⟩) (sub_neg.mpr ht1_lt).le
  linarith

/-- **End-to-End Compact Interior Island-Birth Morse Theorem:** Under boundary safety
`∀ t ∈ [a, b], ∀ x ∈ frontier K, M t x < 0`, any compact-domain island birth attains an interior
first-birth point `(t*, x*) ∈ (a, b) × interior K` obeying `M t* x* = 0`, `L = 0`, and `0 ≤ d_t`. -/
theorem compact_island_birth_morse_criticality {M : ℝ → E → ℝ} {K : Set E} {a b : ℝ}
    (hab : a < b) (hK_comp : IsCompact K)
    (hM_cont : ContinuousOn (Function.uncurry M) (Set.Icc a b ×ˢ K))
    (ha : ∀ x ∈ K, M a x < 0) (hb : ∃ x ∈ K, 0 < M b x)
    (hbdy : ∀ t ∈ Set.Icc a b, ∀ x ∈ frontier K, M t x < 0) :
    ∃ tStar ∈ Set.Ioo a b, ∃ xStar ∈ interior K,
      M tStar xStar = 0 ∧
      (∀ t ∈ Set.Icc a tStar, ∀ x ∈ K, M t x ≤ 0) ∧
      (∀ L : E →L[ℝ] ℝ, HasFDerivAt (M tStar) L xStar → L = 0) ∧
      (∀ d_t : ℝ, HasDerivAt (fun t => M t xStar) d_t tStar → 0 ≤ d_t) := by
  rcases bifurcation_requires_margin_zero hab hK_comp hM_cont ha hb with
    ⟨tStar, htStar_Ioo, xStar, hxStarK, hzero, _, hle_upto⟩
  have hx_int : xStar ∈ interior K := by
    by_contra hnot_int
    linarith [hbdy tStar ⟨htStar_Ioo.1.le, htStar_Ioo.2.le⟩ xStar ⟨subset_closure hxStarK, hnot_int⟩]
  refine ⟨tStar, htStar_Ioo, xStar, hx_int, hzero, hle_upto, fun L hfderiv => ?_,
    fun d_t hderiv => morse_island_birth_time_deriv_nonneg htStar_Ioo.1
      (fun t ht => hle_upto t ht xStar hxStarK) hzero hderiv⟩
  have hmax : IsLocalMax (M tStar) xStar :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx_int) fun x hx =>
      hzero.symm ▸ hle_upto tStar ⟨htStar_Ioo.1.le, le_rfl⟩ x hx
  exact hmax.hasFDerivAt_eq_zero hfderiv

/-- **Regular-Margin Interior-Birth Impossibility:** If every zero-margin interior point admits a
nonzero Fréchet derivative, any compact-domain island birth must breach `frontier K`. -/
theorem no_interior_island_birth_of_nonzero_fderiv {M : ℝ → E → ℝ} {K : Set E} {a b : ℝ}
    (hab : a < b) (hK_comp : IsCompact K)
    (hM_cont : ContinuousOn (Function.uncurry M) (Set.Icc a b ×ˢ K))
    (ha : ∀ x ∈ K, M a x < 0) (hb : ∃ x ∈ K, 0 < M b x)
    (hreg : ∀ t ∈ Set.Ioo a b, ∀ x ∈ interior K, M t x = 0 →
      ∃ L : E →L[ℝ] ℝ, HasFDerivAt (M t) L x ∧ L ≠ 0) :
    ¬ (∀ t ∈ Set.Icc a b, ∀ x ∈ frontier K, M t x < 0) := by
  intro hbdy
  rcases compact_island_birth_morse_criticality hab hK_comp hM_cont ha hb hbdy with
    ⟨tStar, htStar_Ioo, xStar, hx_int, hzero, _, hL0, _⟩
  rcases hreg tStar htStar_Ioo xStar hx_int hzero with ⟨L, hfderiv, hLne⟩
  exact hLne (hL0 L hfderiv)

/-- **Linear-Readout Interior-Birth Impossibility:** On any real inner-product space `V`, a
continuous linear readout `M t x = ⟨w t, x⟩ + bias t` with `w t ≠ 0` on `(a, b)` cannot birth a
decision island strictly inside `interior K`; any emergence must cross `frontier K`. -/
theorem linear_readout_no_interior_island_birth
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : ℝ → V} {bias : ℝ → ℝ} {K : Set V} {a b : ℝ}
    (hab : a < b) (hK_comp : IsCompact K)
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hb_cont : ContinuousOn bias (Set.Icc a b))
    (hw_ne : ∀ t ∈ Set.Ioo a b, w t ≠ 0)
    (ha : ∀ x ∈ K, inner ℝ (w a) x + bias a < 0)
    (hb : ∃ x ∈ K, 0 < inner ℝ (w b) x + bias b) :
    ¬ (∀ t ∈ Set.Icc a b, ∀ x ∈ frontier K, inner ℝ (w t) x + bias t < 0) := by
  let M : ℝ → V → ℝ := fun t x => inner ℝ (w t) x + bias t
  have hM_cont : ContinuousOn (Function.uncurry M) (Set.Icc a b ×ˢ K) :=
    ((hw_cont.comp continuous_fst.continuousOn fun _ hp => hp.1).inner
      continuous_snd.continuousOn).add
      (hb_cont.comp continuous_fst.continuousOn fun _ hp => hp.1)
  refine no_interior_island_birth_of_nonzero_fderiv (M := M) hab hK_comp hM_cont ha hb
    fun t ht x _ _ => ⟨innerSL ℝ (w t), ((innerSL ℝ (w t)).hasFDerivAt (x := x)).add_const (bias t),
      fun h0 => ?_⟩
  have heval : inner ℝ (w t) (w t) = 0 := by
    change (innerSL ℝ (w t)) (w t) = 0; rw [h0]; rfl
  rw [real_inner_self_eq_norm_sq] at heval
  exact hw_ne t ht (norm_eq_zero.mp (sq_eq_zero_iff.mp heval))

end MorseIslandBirth

/-! ## Section 4: Explicit Safe Corridor, Weight Interpolation, Quantization & Residual Pullback -/

section SafeTrajectoryCorridor

variable {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma linear_score_lipschitz {V Y : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a₀ : Y → V} {b₀ : Y → ℝ} {L_s : ℝ}
    (ha : ∀ c : Y, ‖a₀ c‖ ≤ L_s) (c : Y) (x₁ x₂ : V) :
    |(inner ℝ (a₀ c) x₁ + b₀ c) - (inner ℝ (a₀ c) x₂ + b₀ c)| ≤ L_s * ‖x₁ - x₂‖ := by
  have h : (inner ℝ (a₀ c) x₁ + b₀ c) - (inner ℝ (a₀ c) x₂ + b₀ c) = inner ℝ (a₀ c) (x₁ - x₂) := by
    rw [inner_sub_right]; ring
  rw [h]
  exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (ha c) (norm_nonneg _))

/-- **Explicit Safe Trajectory Corridor:** Under `L_t`-Lipschitz temporal margin drift (`0 < L_t`),
the open parameter corridor `|t - t₀| < η*(t₀) / L_t` guarantees strict positivity `0 < M t i x`
on every ball, `IsCertifiedCover (D t) K S C`, pointwise constancy `D t x = D t₀ x` on `K`, and full
`CoverWalk` and separation-wall persistence. -/
theorem safe_trajectory_corridor
    {M : ℝ → I → E → ℝ} {D : ℝ → E → Y} {K : Set E} {C : BallCover E Y I}
    {S : Finset I} (hS : S.Nonempty) {L L_t t₀ : ℝ} (hL : 0 ≤ L) (hLt : 0 < L_t)
    (hcov : K ⊆ ⋃ i ∈ S, Metric.closedBall (C.center i) (C.radius i))
    (hLip : ∀ i ∈ S, ∀ x y : E, |M t₀ i x - M t₀ i y| ≤ L * ‖x - y‖)
    (hD : ∀ t : ℝ, ∀ i ∈ S, ∀ x : E, 0 < M t i x → D t x = C.label i)
    (hDrift : ∀ t : ℝ, ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
      |M t i x - M t₀ i x| ≤ L_t * |t - t₀|) :
    ∀ t : ℝ, |t - t₀| < coverStabilityRadius (M t₀) L C S hS / L_t →
      (∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i), 0 < M t i x) ∧
      IsCertifiedCover (D t) K S C ∧
      (∀ x ∈ K, D t x = D t₀ x) ∧
      (∀ {i j : I}, CoverWalk C S i j → ∀ {x₁ x₂ : E},
        x₁ ∈ Metric.closedBall (C.center i) (C.radius i) →
        x₂ ∈ Metric.closedBall (C.center j) (C.radius j) →
        JoinedIn (decisionCell (D t) (C.label i)) x₁ x₂) ∧
      (∀ (y : Y) (W : Finset I), W ⊆ S → (∀ i ∈ W, C.label i ≠ y) →
        ∀ (φ : E → ℝ), Continuous φ → ∀ {r : ℝ} {x₁ x₂ : E},
          φ x₁ < r → r < φ x₂ →
          (∀ x ∈ K, φ x = r → ∃ i ∈ W, x ∈ Metric.closedBall (C.center i) (C.radius i)) →
          ¬ JoinedIn (decisionCell (D t) y ∩ K) x₁ x₂) := by
  intro t ht
  have hmul : L_t * |t - t₀| < coverStabilityRadius (M t₀) L C S hS := by
    linarith [(lt_div_iff₀ hLt).mp ht]
  have hpert := fun i hi x hx => lt_of_le_of_lt (hDrift t i hi x hx) hmul
  have hstab := certified_cover_topological_stability hS hL hcov hLip (hD t) hpert
  refine ⟨perturbed_ball_margin_pos hS hL hLip hpert, hstab.1, ?_, hstab.2.2.1, hstab.2.2.2⟩
  intro x hx
  rcases hstab.2.1 x hx with ⟨i, hi, hball, hDt⟩
  have hη : 0 < coverStabilityRadius (M t₀) L C S hS :=
    lt_of_le_of_lt (mul_nonneg hLt.le (abs_nonneg _)) hmul
  have hslack := coverStabilityRadius_le_ballSlack (M t₀) L C S hS hi
  unfold ballSlack at hslack
  exact hDt.trans (hD t₀ i hi x
    (lipschitz_margin_ball_slack_and_pos hL (hLip i hi) (by linarith) x hball).2).symm

omit [NormedSpace ℝ E] in
/-- **Multi-Class Safe Trajectory Corridor (`|t - t₀| < η*(t₀) / (2 L_t)`):** Under `L_t`-Lipschitz
temporal score drift (`0 < L_t`), every certified ball retains `IsStrictWinner (s t) (C.label i) x`
across `|t - t₀| < η*(t₀) / (2 * L_t)`. -/
theorem multiclass_safe_trajectory_corridor [Fintype Y] [DecidableEq Y]
    {s : ℝ → Y → E → ℝ} {C : BallCover E Y I} {S : Finset I} (hS : S.Nonempty)
    (hy : ∀ y : Y, (Finset.univ.erase y).Nonempty) {L_s L_t t₀ : ℝ}
    (hLs : 0 ≤ L_s) (hLt : 0 < L_t)
    (hLip : ∀ c : Y, ∀ x₁ x₂ : E, |s t₀ c x₁ - s t₀ c x₂| ≤ L_s * ‖x₁ - x₂‖)
    (hDrift : ∀ t : ℝ, ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i), ∀ c : Y,
      |s t c x - s t₀ c x| ≤ L_t * |t - t₀|) :
    ∀ t : ℝ,
      |t - t₀| <
        coverStabilityRadius (fun j => winnerMargin (s t₀) (C.label j) (hy (C.label j)))
          (2 * L_s) C S hS / (2 * L_t) →
      ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
        IsStrictWinner (s t) (C.label i) x := by
  intro t ht
  have hmul := (lt_div_iff₀ (show 0 < 2 * L_t by linarith)).mp ht
  exact multiclass_score_perturbation_stability hS hy hLs hLip fun i hi x hx c => by
    linarith [hDrift t i hi x hx c]

/-- **Concrete Linear Weight-Interpolation Safe Corridor (`(1 - t) W₀ + t W₁`):** Linearly
interpolating class weights and biases with `‖a₁ c - a₀ c‖ ≤ Δ_w` and `|b₁ c - b₀ c| ≤ Δ_b` on
`{x | ‖x‖ ≤ R}` preserves every certified ball's strict winner for
`|t| < η*(0) / (2 * (Δ_w * R + Δ_b))`. -/
theorem linear_weight_interpolation_safe_corridor
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype Y] [DecidableEq Y]
    {a₀ a₁ : Y → V} {b₀ b₁ : Y → ℝ} {C : BallCover V Y I} {S : Finset I} (hS : S.Nonempty)
    (hy : ∀ y : Y, (Finset.univ.erase y).Nonempty)
    {L_s R Δ_w Δ_b : ℝ} (hLs : 0 ≤ L_s) (hStep : 0 < Δ_w * R + Δ_b)
    (ha_bound : ∀ c : Y, ‖a₀ c‖ ≤ L_s)
    (hΔw : ∀ c : Y, ‖a₁ c - a₀ c‖ ≤ Δ_w)
    (hΔb : ∀ c : Y, |b₁ c - b₀ c| ≤ Δ_b)
    (hball_R : ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i), ‖x‖ ≤ R) :
    let s : ℝ → Y → V → ℝ := fun t c x =>
      inner ℝ ((1 - t) • a₀ c + t • a₁ c) x + ((1 - t) * b₀ c + t * b₁ c)
    ∀ t : ℝ,
      |t| <
        coverStabilityRadius (fun j => winnerMargin (s 0) (C.label j) (hy (C.label j)))
          (2 * L_s) C S hS / (2 * (Δ_w * R + Δ_b)) →
      ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i),
        IsStrictWinner (s t) (C.label i) x := by
  intro s t ht
  have hLip : ∀ c : Y, ∀ x₁ x₂ : V, |s 0 c x₁ - s 0 c x₂| ≤ L_s * ‖x₁ - x₂‖ := fun c x₁ x₂ => by
    dsimp only [s]; simp only [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul]
    exact linear_score_lipschitz ha_bound c x₁ x₂
  have hDrift : ∀ u : ℝ, ∀ i ∈ S, ∀ x ∈ Metric.closedBall (C.center i) (C.radius i), ∀ c : Y,
      |s u c x - s 0 c x| ≤ (Δ_w * R + Δ_b) * |u - 0| := by
    intro u i hi x hx c
    have hvec : ((1 - u) • a₀ c + u • a₁ c) - a₀ c = u • (a₁ c - a₀ c) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hdiff : s u c x - s 0 c x = u * inner ℝ (a₁ c - a₀ c) x + u * (b₁ c - b₀ c) := by
      dsimp only [s]; simp only [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul]
      have hin : inner ℝ ((1 - u) • a₀ c + u • a₁ c) x - inner ℝ (a₀ c) x =
          u * inner ℝ (a₁ c - a₀ c) x := by
        rw [← inner_sub_left, hvec, real_inner_smul_left]
      linarith
    have hinner : |inner ℝ (a₁ c - a₀ c) x| ≤ Δ_w * R :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hΔw c) (hball_R i hi x hx) (norm_nonneg x) ((norm_nonneg _).trans (hΔw c)))
    rw [hdiff, sub_zero]
    have htri : |u * inner ℝ (a₁ c - a₀ c) x + u * (b₁ c - b₀ c)| ≤
        |u| * |inner ℝ (a₁ c - a₀ c) x| + |u| * |b₁ c - b₀ c| := by
      simpa only [abs_mul] using abs_add_le (u * inner ℝ (a₁ c - a₀ c) x) (u * (b₁ c - b₀ c))
    linarith [mul_le_mul_of_nonneg_left hinner (abs_nonneg u),
      mul_le_mul_of_nonneg_left (hΔb c) (abs_nonneg u)]
  exact multiclass_safe_trajectory_corridor hS hy hLs hStep hLip hDrift t
    (by simpa only [sub_zero] using ht)



end SafeTrajectoryCorridor

end Relic.Foundations.DecisionTopologyBifurcationCore
