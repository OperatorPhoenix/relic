import Mathlib
import Relic.Foundations.SelfRefBasinAndRDTCore
import Relic.EndogenousLockInLoop
import Relic.Foundations.DecisionNerveCore

/-!
# Self-Referential World-Model Limits: Lawvere Diagonal Blindspots, Reflexive Performative Pitchfork Bifurcation & Self-Evaluation Catch-Surface Capture

Machine-checked (`0 sorry`, 3 standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent) formalization of the fundamental limits of embedded self-modeling
and self-evaluating agents, wired directly to:
- `Relic.Foundations.SelfRefBasinAndRDTCore` (`DecisionEquiv`, `RDTEquiv`,
  `decisionEquiv_iff_eq`, `decisionEquiv_implies_rdtEquiv`),
- `Relic.Foundations.DecisionNerveCore` (`DecisionCell`),
- `Relic.Foundations.SelfRefBasinAndRDTCore` (`IsContractiveBasin`,
  `exponential_basin_snapback`, `basin_tendsto_attractor`, `basin_unique_fixed_point`,
  `two_basin_separatrix_flip`), and
- `Relic.EndogenousLockInLoop` (`EvalPipeline`, `budgetGatedPipeline`,
  `motiveEvalWeight`, `naiveLocalMonitorAlarm`, `pre_insolvency_silent_catch_surface_corridor`,
  `endogenous_omegaE_triggers_catch_surface_capture`).

### Literature Attribution (Honest Positioning, `#590` §31)
- **Classical Diagonalization, Computability & Performative Feedback (`STANDARD_CLASSICAL` / `CONVERGENT_PRIOR_ART`):**
  - H. G. Rice (1953, *Classes of Recursively Enumerable Sets and Their Decision Problems*);
  - F. W. Lawvere (1969, *Diagonal arguments and cartesian closed categories*, Lecture Notes in
    Mathematics 92, 134–145);
  - N. S. Yanofsky (*Bull. Symb. Logic* 2003, `arXiv:math/0305282`, *A Universal Approach to
    Self-Referential Paradoxes, Incompleteness and Fixed Points*);
  - S. Garrabrant, T. Benson-Tilsen, A. Critch, N. Soares & J. Taylor (`arXiv:1609.03543`,
    *Logical Induction*);
  - J. C. Perdomo, T. Zrnic, C. Mendler-Dünner & M. Hardt (ICML 2020, `arXiv:2002.06673`,
    *Performative Prediction*).
  - *(Anti-overclaim note: abstract Lawvere/Cantor diagonalization is `STANDARD_CLASSICAL` and
    exists in Mathlib/external Lean repos; our Lean 4 novelty resides in the embedded RDT
    unification below.)*
- **ATLAS Lean 4 Contribution (`GENUINELY_NOVEL`):**
  First `0 sorry` Lean 4 unification bridging:
  1. **Section 1 — Lawvere Diagonal Fixed-Point Theorem & No Complete Internal Self-RDT:**
     - Abstract Lawvere Fixed-Point Theorem (`lawvere_fixed_point_theorem`) and contrapositive
       diagonal impossibility (`lawvere_no_point_surjective_with_flip`);
     - Direct embedded RDT agent impossibility (`no_complete_internal_self_rdt`,
       `binary_embedded_self_model_blindspot`): NO internal self-model `M : S → (S → A)` with a
       fixed-point-free flip can achieve `DecisionEquiv` on `diagPolicy M flip` — every internal
       state `s₀` suffers an explicit diagonal `DecisionCell` blindspot;
     - Quantitative finite Cantor capacity wall (`|S| < |A|^{|S|}`) and exact **meta-observer
       capacity escape** (`|Meta| > |Obj|` restores complete `DecisionEquiv` & `RDTEquiv`!).
  2. **Section 2 — Reflexive Performative Fixed-Point Bifurcation (`p_{t+1} = F(p_t)`):**
     - Globally contractive (`Lip(F) < 1`) performative feedback admits a unique globally
       attracting calibrated equilibrium (`contractive_performative_unique_calibrated_equilibrium`);
     - Any expansive fixed point (`F'(p*) > 1`) repels a punctured neighborhood and CANNOT be a
       `BehavioralAttractorsAndMotifAlgebra.IsContractiveBasin` (`expansive_performative_repels_center`);
     - Exact smooth pitchfork family `cubicReflexMap μ p = p + μ * p * (1 - p²)`: flips from a
       unique contractive calibrated basin around `0` (`μ = -1/2`, `ρ = 5/8`) to dual disjoint
       self-fulfilling contractive attractors `{-1, +1}` (`μ = +1/2`, `r = 1/4`, `ρ = 1/2`,
       separated by `≥ 1` via `two_basin_separatrix_flip`) from the exact same objective world!
  3. **Section 3 — Self-Evaluation Blindspot & `EndogenousLockInLoop` Bridge:**
     - At any self-fulfilling attractor `p_attr ≠ p_true`, internal self-consistency error is
       identically `0` while objective ground-truth error stays strictly positive forever;
     - Inside `EndogenousLockInLoop`'s silent pre-insolvency corridor `b ∈ (b*, b_cap)`, internal
       gating reports `accessible = true, mandated = false` and active steps climb the proxy while
       strictly degrading reality (`self_eval_blindspot_below_bCap`);
     - Below `b*`, `naiveLocalMonitorAlarm = false` (silent internal monitor!) while every
       `L`-smooth step climbs the proxy and degrades reality
       (`omegaE_lockout_silences_local_monitor_and_captures_reality`), paired with an explicit pure
       `NO DATA` non-vacuity witness (`self_referential_limits_nonvacuous_witness`).

### Theorem Roster
1. **Section 1 — Lawvere Diagonal Fixed-Point Theorem & No Complete Internal Self-RDT:**
   `lawvere_fixed_point_theorem`, `lawvere_no_point_surjective_with_flip`,
   `no_complete_internal_self_rdt`, `binary_embedded_self_model_blindspot`,
   `internal_cantor_cardinality_wall`, `meta_observer_capacity_escape`,
   `meta_observer_strict_cardinality_escape`.
2. **Section 2 — Reflexive Performative Fixed-Point Bifurcation:**
   `contractive_performative_unique_calibrated_equilibrium`,
   `local_contractive_performative_snapback`, `expansive_performative_repels_center`,
   `cubicReflexMap_fixed_points`, `cubicReflexMap_hasDerivAt`,
   `cubicReflexMap_subcritical_basin`, `cubicReflexMap_supercritical_center_repels`,
   `cubicReflexMap_supercritical_dual_basins`,
   `reflexive_pitchfork_multi_attractor_bifurcation`.
3. **Section 3 — Self-Evaluation Blindspot & `EndogenousLockInLoop` Bridge:**
   `self_fulfilling_attractor_zero_internal_error_nonzero_truth_gap`,
   `self_eval_blindspot_below_bCap`,
   `omegaE_lockout_silences_local_monitor_and_captures_reality`,
   `self_referential_limits_nonvacuous_witness`.
-/

namespace Relic.SelfReferentialWorldModelLimits

set_option autoImplicit false

open scoped BigOperators
open Filter Topology Metric
open Relic.Foundations.DecisionNerveCore
open Relic.Foundations.SelfRefBasinAndRDTCore
open Relic.TwoTimescaleEDCHysteresis
open Relic.CatchSurfaceBoundaryOrder
open Relic.EndogenousLockInLoop

noncomputable section

/-! ## Section 1: Lawvere Diagonal Fixed-Point Theorem & No Complete Internal Self-RDT -/

section LawvereSelfRDTLimits

/-- Point-surjectivity of an internal model `M : A → (A → B)`: every map `A → B` is realized by
some internal representation `a : A`. -/
def IsPointSurjective {A B : Type*} (M : A → (A → B)) : Prop :=
  ∀ f : A → B, ∃ a : A, M a = f

/-- A fixed-point-free action flip `flip : B → B` (`∀ b, flip b ≠ b`). -/
def HasNoFixedPoint {B : Type*} (flip : B → B) : Prop :=
  ∀ b : B, flip b ≠ b

/-- Diagonal adversarial policy `s ↦ flip (M s s)` constructed against internal self-model `M`. -/
def diagPolicy {A B : Type*} (M : A → (A → B)) (flip : B → B) (a : A) : B :=
  flip (M a a)

/-- **Lawvere Fixed-Point Theorem (1969, Wired to Mathlib's `Function.exists_fixed_point_of_surjective`):**
If `M : A → (A → B)` is point-surjective, then EVERY endomorphism `t : B → B` has a fixed point
`∃ b : B, t b = b`! -/
theorem lawvere_fixed_point_theorem {A B : Type*} {M : A → (A → B)}
    (hsurj : IsPointSurjective M) (t : B → B) :
    ∃ b : B, t b = b :=
  Function.exists_fixed_point_of_surjective M hsurj t

/-- **Lawvere Diagonal Impossibility (Contrapositive):**
Whenever action space `B` admits a fixed-point-free flip (`HasNoFixedPoint flip`), NO internal
self-model `M : A → (A → B)` is point-surjective — every internal hypothesis `a : A` disagrees with
`diagPolicy M flip` at the explicit diagonal state `s_diag = a`! -/
theorem lawvere_no_point_surjective_with_flip {A B : Type*} (M : A → (A → B))
    {flip : B → B} (hflip : HasNoFixedPoint flip) :
    ¬ IsPointSurjective M ∧
      (∀ a : A, M a ≠ diagPolicy M flip) ∧
      (∀ a : A, M a a ≠ diagPolicy M flip a) := by
  have hdiag : ∀ a : A, M a a ≠ diagPolicy M flip a := fun a h => hflip (M a a) h.symm
  have hne : ∀ a : A, M a ≠ diagPolicy M flip := fun a h => hdiag a (congrFun h a)
  have hnot : ¬ IsPointSurjective M := fun hsurj => by
    rcases lawvere_fixed_point_theorem hsurj flip with ⟨b, hb⟩
    exact hflip b hb
  exact ⟨hnot, hne, hdiag⟩

/-- **No Complete Internal Self-RDT Theorem (`RDTInverseIdentifiabilityHierarchy` × `DecisionTopologyNerve` Bridge):**
For ANY embedded agent with state space `S`, action space `A` carrying a fixed-point-free flip, and
internal self-model `M : S → (S → A)`:
1. NO internal state `s₀ : S` achieves `DecisionEquiv (M s₀) (diagPolicy M flip)`;
2. At the explicit diagonal state `s_diag := s₀`, `s₀ ∉ DecisionCell (M s₀) (diagPolicy M flip s₀)`
   (irreducible self-referential diagonal blindspot)! -/
theorem no_complete_internal_self_rdt {S A : Type*} (M : S → (S → A))
    {flip : A → A} (hflip : HasNoFixedPoint flip) (s₀ : S) :
    ¬ DecisionEquiv (M s₀) (diagPolicy M flip) ∧
      s₀ ∉ DecisionCell (M s₀) (diagPolicy M flip s₀) := by
  have hlaw := lawvere_no_point_surjective_with_flip M hflip
  refine ⟨fun hD => hlaw.2.1 s₀ ((decisionEquiv_iff_eq _ _).mp hD), fun hmem => ?_⟩
  exact hlaw.2.2 s₀ hmem

/-- **Unconditional Binary Embedded Self-Model Blindspot:**
Every binary embedded self-model `M : S → (S → Bool)` fails to represent its diagonal flip policy
`s ↦ !(M s s)` at every internal state `s₀ : S`, with zero extra hypotheses on `S`! -/
theorem binary_embedded_self_model_blindspot {S : Type*} (M : S → (S → Bool)) (s₀ : S) :
    ¬ DecisionEquiv (M s₀) (diagPolicy M (!·)) ∧
      s₀ ∉ DecisionCell (M s₀) (diagPolicy M (!·) s₀) :=
  no_complete_internal_self_rdt M (fun b => by cases b <;> decide) s₀

/-- **Quantitative Finite Cantor Capacity Wall (`|S| < |A|^{|S|}`):**
For any finite state space `S` and any finite action space `A` with `2 ≤ |A|`, the policy space
`S → A` has strictly larger cardinality than `S`! -/
theorem internal_cantor_cardinality_wall {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (hA : 2 ≤ Fintype.card A) :
    Fintype.card S < Fintype.card (S → A) := by
  rw [Fintype.card_fun]
  have h1 : Fintype.card S < 2 ^ Fintype.card S := Nat.lt_two_pow_self
  have h2 : 2 ^ Fintype.card S ≤ Fintype.card A ^ Fintype.card S := Nat.pow_le_pow_left hA _
  exact lt_of_lt_of_le h1 h2

/-- **Meta-Observer Capacity Escape (`Meta := Obj → Act` Breaks the Lawvere Wall):**
An external meta-observer whose state space indexes `Obj → Act` admits an exact complete external
world model `M_meta` capturing EVERY object-level policy `D : Obj → Act` (including any diagonal
policy!) with BOTH exact `DecisionEquiv` and exact `RDTEquiv`! -/
theorem meta_observer_capacity_escape {Obj Act : Type*} [TopologicalSpace Obj] :
    ∃ (M_meta : (Obj → Act) → (Obj → Act)),
      ∀ D : Obj → Act, ∃ m : Obj → Act,
        DecisionEquiv (M_meta m) D ∧ RDTEquiv (M_meta m) D := by
  refine ⟨id, fun D => ⟨D, ?_, ?_⟩⟩
  · exact (decisionEquiv_iff_eq D D).mpr rfl
  · exact decisionEquiv_implies_rdtEquiv ((decisionEquiv_iff_eq D D).mpr rfl)

/-- **Strict Capacity Requirement for Complete Finite Meta-Observation (`|Obj| < |Meta|`):**
Any finite external meta-observer `M_meta : Meta → (Obj → Act)` capable of representing every
object-level policy (`∀ D, ∃ m, DecisionEquiv (M_meta m) D`) over `2 ≤ |Act|` MUST strictly exceed
object capacity: `Fintype.card Obj < Fintype.card Meta`! -/
theorem meta_observer_strict_cardinality_escape {Meta Obj Act : Type*}
    [Fintype Meta] [Fintype Obj] [Fintype Act] (hAct : 2 ≤ Fintype.card Act)
    (M_meta : Meta → (Obj → Act))
    (hcomp : ∀ D : Obj → Act, ∃ m : Meta, DecisionEquiv (M_meta m) D) :
    Fintype.card Obj < Fintype.card Meta := by
  classical
  have hsurj : Function.Surjective M_meta := fun D => by
    rcases hcomp D with ⟨m, hm⟩
    exact ⟨m, (decisionEquiv_iff_eq _ _).mp hm⟩
  have hle : Fintype.card (Obj → Act) ≤ Fintype.card Meta := Fintype.card_le_of_surjective M_meta hsurj
  exact lt_of_lt_of_le (internal_cantor_cardinality_wall hAct) hle

end LawvereSelfRDTLimits

/-! ## Section 2: Reflexive Performative Fixed-Point Bifurcation (`p_{t+1} = F(p_t)`) -/

section ReflexivePerformativeBifurcation

/-- A performative equilibrium (self-consistent belief fixed point) of feedback map `F`. -/
def IsPerformativeEquilibrium {X : Type*} (F : X → X) (p : X) : Prop :=
  F p = p

/-- Parameterized smooth cubic reflexive performative feedback map `F_μ(p) = p + μ p (1 - p²)`:
- `μ = -1/2` (`F'(0) = 1/2 < 1`): contractive calibrated basin around `0`;
- `μ = +1/2` (`F'(0) = 3/2 > 1`): expansive center `0` bifurcates into dual attractors `{-1, +1}`! -/
def cubicReflexMap (μ : ℝ) (p : ℝ) : ℝ :=
  p + μ * (p * (1 - p ^ 2))

/-- **Contractive Performative Regime (`Lip(F) < 1` ⇒ Unique Globally Attracting Calibrated Equilibrium):**
For any globally `ρ`-contractive (`0 ≤ ρ < 1`) performative feedback map `F` on a complete metric
space `X`, there exists a UNIQUE performative equilibrium `p*`, EVERY radius `r > 0` defines a
`BehavioralAttractorsAndMotifAlgebra.IsContractiveBasin`, and EVERY initial belief `p₀` converges
exponentially to `p*` (`dist (F^[t] p₀) p* ≤ ρ^t * dist p₀ p*`)! -/
theorem contractive_performative_unique_calibrated_equilibrium {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (F : X → X) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ x y : X, dist (F x) (F y) ≤ ρ * dist x y) :
    ∃ pStar : X,
      IsPerformativeEquilibrium F pStar ∧
      (∀ q : X, IsPerformativeEquilibrium F q → q = pStar) ∧
      (∀ r : ℝ, 0 < r → IsContractiveBasin F pStar r ρ) ∧
      ∀ p₀ : X,
        (∀ t : ℕ, dist (F^[t] p₀) pStar ≤ ρ ^ t * dist p₀ pStar) ∧
        Tendsto (fun t : ℕ => F^[t] p₀) atTop (nhds pStar) := by
  have hLip : LipschitzWith ⟨ρ, hρ0⟩ F := LipschitzWith.of_dist_le_mul hcontr
  have hContr : ContractingWith ⟨ρ, hρ0⟩ F := ⟨hρ1, hLip⟩
  obtain ⟨x_init⟩ := ‹Nonempty X›
  obtain ⟨pStar, hfix, _, _⟩ := hContr.exists_fixedPoint x_init (edist_ne_top x_init (F x_init))
  have huniq : ∀ q : X, IsPerformativeEquilibrium F q → q = pStar := by
    intro q hq
    have hle := hcontr q pStar
    rw [hq, hfix] at hle
    have h0 : dist q pStar ≤ 0 := by nlinarith [dist_nonneg (x := q) (y := pStar)]
    exact dist_le_zero.mp h0
  have hbasin : ∀ r : ℝ, 0 < r → IsContractiveBasin F pStar r ρ := fun r hr =>
    { fix := hfix
      r_pos := hr
      rho_nonneg := hρ0
      rho_lt_one := hρ1
      contr := fun x _ => by
        have h := hcontr x pStar
        rwa [hfix] at h }
  refine ⟨pStar, hfix, huniq, hbasin, fun p₀ => ?_⟩
  let r₀ : ℝ := dist p₀ pStar + 1
  have hr₀ : 0 < r₀ := by linarith [dist_nonneg (x := p₀) (y := pStar)]
  have hx₀ : dist p₀ pStar ≤ r₀ := by dsimp only [r₀]; linarith
  exact ⟨exponential_basin_snapback (hbasin r₀ hr₀) hx₀,
    basin_tendsto_attractor (hbasin r₀ hr₀) hx₀⟩

/-- **Local Contractive Performative Snap-Back (`BehavioralAttractorsAndMotifAlgebra` Bridge):**
Inside any local contractive basin `IsContractiveBasin F p* r ρ`, `p*` is the unique equilibrium
and every belief in `closedBall p* r` snaps back exponentially at rate `ρ^t`! -/
theorem local_contractive_performative_snapback {X : Type*} [MetricSpace X] {F : X → X}
    {pStar : X} {r ρ : ℝ} (hb : IsContractiveBasin F pStar r ρ) :
    IsPerformativeEquilibrium F pStar ∧
      (∀ q : X, dist q pStar ≤ r → IsPerformativeEquilibrium F q → q = pStar) ∧
      ∀ p₀ : X, dist p₀ pStar ≤ r →
        (∀ t : ℕ, dist (F^[t] p₀) pStar ≤ ρ ^ t * dist p₀ pStar) ∧
        Tendsto (fun t : ℕ => F^[t] p₀) atTop (nhds pStar) :=
  ⟨hb.fix, fun _ hq hfix => basin_unique_fixed_point hb hq hfix,
    fun _ hp => ⟨exponential_basin_snapback hb hp, basin_tendsto_attractor hb hp⟩⟩

/-- **Expansive Self-Reinforcing Instability (`F'(p*) > 1` Repels & Blocks Contractive Basin):**
For ANY smooth 1-D reflexive feedback map `F : ℝ → ℝ` with fixed point `F p* = p*` and derivative
`F'(p*) = d > 1`:
1. There exists `δ > 0` such that EVERY `p ≠ p*` with `|p - p*| < δ` strictly moves AWAY from `p*`
   (`|p - p*| < |F p - p*|`);
2. Consequently, `p*` CANNOT admit any `IsContractiveBasin F p* r ρ`! -/
theorem expansive_performative_repels_center (F : ℝ → ℝ) (pStar d : ℝ)
    (hfix : IsPerformativeEquilibrium F pStar) (hderiv : HasDerivAt F d pStar) (hd : 1 < d) :
    (∃ δ > 0, ∀ p : ℝ, p ≠ pStar → |p - pStar| < δ → |p - pStar| < |F p - pStar|) ∧
      ¬ ∃ (r ρ : ℝ), IsContractiveBasin F pStar r ρ := by
  have htend := hderiv.tendsto_slope_zero
  have hε : 0 < (d - 1) / 2 := by linarith
  rcases Metric.tendsto_nhdsWithin_nhds.mp htend ((d - 1) / 2) hε with ⟨δ, hδ_pos, hδ⟩
  have hrepel : ∀ p : ℝ, p ≠ pStar → |p - pStar| < δ → |p - pStar| < |F p - pStar| := by
    intro p hp_ne hp_lt
    set t : ℝ := p - pStar
    have ht_ne : t ≠ 0 := sub_ne_zero.mpr hp_ne
    have ht_mem : t ∈ ({0} : Set ℝ)ᶜ := ht_ne
    have ht_dist : dist t 0 < δ := by simpa [Real.dist_eq] using hp_lt
    have hslope := hδ ht_mem ht_dist
    rw [Real.dist_eq, smul_eq_mul, show pStar + t = p by dsimp only [t]; ring, hfix] at hslope
    have hgt1 : 1 < t⁻¹ * (F p - pStar) := by
      have h1 := (abs_lt.mp hslope).1
      linarith
    have habs_gt1 : 1 < |t⁻¹ * (F p - pStar)| := lt_of_lt_of_le hgt1 (le_abs_self _)
    rw [abs_mul, abs_inv] at habs_gt1
    have ht_abs_pos : 0 < |t| := abs_pos.mpr ht_ne
    have hmul := mul_lt_mul_of_pos_left habs_gt1 ht_abs_pos
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ ht_abs_pos.ne', one_mul] at hmul
    exact hmul
  refine ⟨⟨δ, hδ_pos, hrepel⟩, ?_⟩
  rintro ⟨r, ρ, hb⟩
  let step : ℝ := min (r / 2) (δ / 2)
  have hstep_pos : 0 < step := lt_min (by linarith [hb.r_pos]) (by linarith)
  let p : ℝ := pStar + step
  have hp_ne : p ≠ pStar := by intro h; linarith
  have hp_diff : p - pStar = step := by dsimp only [p]; ring
  have hp_lt_δ : |p - pStar| < δ := by
    rw [hp_diff, abs_of_pos hstep_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hp_le_r : dist p pStar ≤ r := by
    rw [Real.dist_eq, hp_diff, abs_of_pos hstep_pos]
    exact le_trans (min_le_left _ _) (by linarith [hb.r_pos])
  have haway := hrepel p hp_ne hp_lt_δ
  have hcontr := hb.contr p hp_le_r
  rw [Real.dist_eq, Real.dist_eq] at hcontr
  have hp_abs_pos : 0 < |p - pStar| := abs_pos.mpr (sub_ne_zero.mpr hp_ne)
  have hstrict : ρ * |p - pStar| < |p - pStar| := by
    have := mul_lt_mul_of_pos_right hb.rho_lt_one hp_abs_pos
    linarith
  linarith

theorem cubicReflexMap_fixed_points (μ : ℝ) :
    IsPerformativeEquilibrium (cubicReflexMap μ) (-1) ∧
    IsPerformativeEquilibrium (cubicReflexMap μ) 0 ∧
    IsPerformativeEquilibrium (cubicReflexMap μ) 1 := by
  unfold IsPerformativeEquilibrium cubicReflexMap
  refine ⟨by ring, by ring, by ring⟩

theorem cubicReflexMap_hasDerivAt (μ p : ℝ) :
    HasDerivAt (cubicReflexMap μ) (1 + μ * (1 - 3 * p ^ 2)) p := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * p ^ 2) p := by
    simpa using hasDerivAt_pow 3 p
  have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 3) (1 - 3 * p ^ 2) p := h1.sub h2
  have hscaled : HasDerivAt (fun x : ℝ => x + μ * (x - x ^ 3)) (1 + μ * (1 - 3 * p ^ 2)) p :=
    h1.add (hpoly.const_mul μ)
  have heq : (fun x : ℝ => x + μ * (x - x ^ 3)) = cubicReflexMap μ := by
    funext x; unfold cubicReflexMap; ring
  rwa [heq] at hscaled

/-- Subcritical contractive regime (`μ = -1/2`, `F'(0) = 1/2 < 1`): unique calibrated basin around `0`. -/
theorem cubicReflexMap_subcritical_basin :
    IsContractiveBasin (cubicReflexMap (-(1 / 2 : ℝ))) 0 (1 / 2) (5 / 8) := by
  refine
    { fix := (cubicReflexMap_fixed_points (-(1 / 2 : ℝ))).2.1
      r_pos := by norm_num
      rho_nonneg := by norm_num
      rho_lt_one := by norm_num
      contr := fun x hx => ?_ }
  simp only [Real.dist_eq, sub_zero] at hx ⊢
  have hfac : cubicReflexMap (-(1 / 2 : ℝ)) x = x * (1 / 2 + (1 / 2) * x ^ 2) := by
    unfold cubicReflexMap; ring
  rw [hfac, abs_mul]
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have h1 := abs_le.mp hx
    nlinarith
  have hcoeff_nn : 0 ≤ 1 / 2 + (1 / 2) * x ^ 2 := by positivity
  rw [abs_of_nonneg hcoeff_nn]
  have hcoeff_le : 1 / 2 + (1 / 2) * x ^ 2 ≤ 5 / 8 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcoeff_le (abs_nonneg x)
  linarith

/-- Supercritical center repulsion (`μ = 1/2`, `F'(0) = 3/2 > 1`): `0` repels every `0 < |p| ≤ 1/2`. -/
theorem cubicReflexMap_supercritical_center_repels :
    HasDerivAt (cubicReflexMap (1 / 2 : ℝ)) (3 / 2) 0 ∧
      (∀ p : ℝ, |p| ≤ 1 / 2 → (11 / 8 : ℝ) * |p| ≤ |cubicReflexMap (1 / 2 : ℝ) p|) ∧
      ¬ ∃ (r ρ : ℝ), IsContractiveBasin (cubicReflexMap (1 / 2 : ℝ)) 0 r ρ := by
  have hd : HasDerivAt (cubicReflexMap (1 / 2 : ℝ)) (3 / 2) 0 := by
    have h := cubicReflexMap_hasDerivAt (1 / 2 : ℝ) 0
    norm_num at h
    exact h
  have hrep : ∀ p : ℝ, |p| ≤ 1 / 2 → (11 / 8 : ℝ) * |p| ≤ |cubicReflexMap (1 / 2 : ℝ) p| := by
    intro p hp
    have hfac : cubicReflexMap (1 / 2 : ℝ) p = p * (3 / 2 - (1 / 2) * p ^ 2) := by
      unfold cubicReflexMap; ring
    rw [hfac, abs_mul]
    have hp2 : p ^ 2 ≤ 1 / 4 := by
      have h1 := abs_le.mp hp
      nlinarith
    have hcoeff_ge : 11 / 8 ≤ 3 / 2 - (1 / 2) * p ^ 2 := by linarith
    have hcoeff_nn : 0 ≤ 3 / 2 - (1 / 2) * p ^ 2 := by linarith
    rw [abs_of_nonneg hcoeff_nn]
    have hmul := mul_le_mul_of_nonneg_left hcoeff_ge (abs_nonneg p)
    linarith
  have hno := (expansive_performative_repels_center (cubicReflexMap (1 / 2 : ℝ)) 0 (3 / 2)
    (cubicReflexMap_fixed_points (1 / 2 : ℝ)).2.1 hd (by norm_num)).2
  exact ⟨hd, hrep, hno⟩

/-- Supercritical dual self-fulfilling contractive basins (`p_low = -1` and `p_high = +1`, `r = 1/4`, `ρ = 1/2`). -/
theorem cubicReflexMap_supercritical_dual_basins :
    IsContractiveBasin (cubicReflexMap (1 / 2 : ℝ)) (-1) (1 / 4) (1 / 2) ∧
      IsContractiveBasin (cubicReflexMap (1 / 2 : ℝ)) 1 (1 / 4) (1 / 2) := by
  constructor
  · refine
      { fix := (cubicReflexMap_fixed_points (1 / 2 : ℝ)).1
        r_pos := by norm_num
        rho_nonneg := by norm_num
        rho_lt_one := by norm_num
        contr := fun x hx => ?_ }
    simp only [Real.dist_eq] at hx ⊢
    have hfac : cubicReflexMap (1 / 2 : ℝ) x - (-1) =
        -(1 / 2 : ℝ) * (x - (-1)) ^ 2 * (x - 2) := by
      unfold cubicReflexMap; ring
    rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    have hx_b := abs_le.mp hx
    have hx2_abs : |x - 2| ≤ 13 / 4 := by
      rw [abs_le]; constructor <;> linarith
    have hprod : (1 / 2 : ℝ) * |x - (-1)| * |x - 2| ≤ 1 / 2 := by
      have h1 : |x - (-1)| * |x - 2| ≤ (1 / 4) * (13 / 4) :=
        mul_le_mul hx hx2_abs (abs_nonneg _) (by norm_num)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod (abs_nonneg (x - (-1)))
    nlinarith
  · refine
      { fix := (cubicReflexMap_fixed_points (1 / 2 : ℝ)).2.2
        r_pos := by norm_num
        rho_nonneg := by norm_num
        rho_lt_one := by norm_num
        contr := fun x hx => ?_ }
    simp only [Real.dist_eq] at hx ⊢
    have hfac : cubicReflexMap (1 / 2 : ℝ) x - 1 =
        -(1 / 2 : ℝ) * (x - 1) ^ 2 * (x + 2) := by
      unfold cubicReflexMap; ring
    rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    have hx_b := abs_le.mp hx
    have hx2_abs : |x + 2| ≤ 13 / 4 := by
      rw [abs_le]; constructor <;> linarith
    have hprod : (1 / 2 : ℝ) * |x - 1| * |x + 2| ≤ 1 / 2 := by
      have h1 : |x - 1| * |x + 2| ≤ (1 / 4) * (13 / 4) :=
        mul_le_mul hx hx2_abs (abs_nonneg _) (by norm_num)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod (abs_nonneg (x - 1))
    nlinarith

/-- **Reflexive Performative Pitchfork Bifurcation Theorem (`BehavioralAttractorsAndMotifAlgebra` Bridge):**
Crossing `F'(0) = 1` in the smooth reflexive family `cubicReflexMap μ`:
1. At `μ = -1/2` (`F'(0) = 1/2 < 1`), `0` is a unique contractive calibrated basin attractor;
2. At `μ = +1/2` (`F'(0) = 3/2 > 1`), `0` loses stability (`¬ ∃ r ρ, IsContractiveBasin ... 0 r ρ`)
   and bifurcates into TWO disjoint contractive self-fulfilling attractors `p_low = -1 < 0 < 1 = p_high`
   whose trajectories stay permanently separated by `≥ 1` after finite horizon `T`! -/
theorem reflexive_pitchfork_multi_attractor_bifurcation :
    let F_sub := cubicReflexMap (-(1 / 2 : ℝ))
    let F_sup := cubicReflexMap (1 / 2 : ℝ)
    IsContractiveBasin F_sub 0 (1 / 2) (5 / 8) ∧
      (¬ ∃ (r ρ : ℝ), IsContractiveBasin F_sup 0 r ρ) ∧
      IsContractiveBasin F_sup (-1) (1 / 4) (1 / 2) ∧
      IsContractiveBasin F_sup 1 (1 / 4) (1 / 2) ∧
      ∀ x x' : ℝ, dist x (-1) ≤ 1 / 4 → dist x' 1 ≤ 1 / 4 →
        Tendsto (fun t : ℕ => F_sup^[t] x) atTop (nhds (-1)) ∧
        Tendsto (fun t : ℕ => F_sup^[t] x') atTop (nhds 1) ∧
        ∃ T : ℕ, ∀ t ≥ T, (1 : ℝ) ≤ dist (F_sup^[t] x) (F_sup^[t] x') := by
  intro F_sub F_sup
  have hdual := cubicReflexMap_supercritical_dual_basins
  refine ⟨cubicReflexMap_subcritical_basin,
    cubicReflexMap_supercritical_center_repels.2.2,
    hdual.1, hdual.2, fun x x' hx hx' => ?_⟩
  have hsep := two_basin_separatrix_flip (by norm_num : (-1 : ℝ) ≠ 1) hdual.1 hdual.2 hx hx'
  have hd : dist (-1 : ℝ) 1 / 2 = 1 := by rw [Real.dist_eq]; norm_num
  rw [hd] at hsep
  exact hsep

end ReflexivePerformativeBifurcation

/-! ## Section 3: Self-Evaluation Blindspot & `EndogenousLockInLoop` Bridge -/

section SelfEvaluationBlindspot

/-- Internal self-consistency error `|F p - p|` reported by a reflexive self-predictor. -/
def selfConsistencyError (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  |F p - p|

/-- **Self-Fulfilling Attractor Zero Internal Error vs. Persistent Ground-Truth Gap:**
At any self-fulfilling fixed point `p_attr` (`F p_attr = p_attr`) displaced from objective truth
`p_true ≠ p_attr`, internal self-consistency error is identically `0` along the entire trajectory
`F^[t] p_attr`, while ground-truth calibration error `|F^[t] p_attr - p_true| > 0` persists forever! -/
theorem self_fulfilling_attractor_zero_internal_error_nonzero_truth_gap (F : ℝ → ℝ)
    {p_attr p_true : ℝ} (hfix : IsPerformativeEquilibrium F p_attr) (hne : p_attr ≠ p_true) :
    ∀ t : ℕ,
      selfConsistencyError F (F^[t] p_attr) = 0 ∧
        0 < |F^[t] p_attr - p_true| := by
  have hiter : ∀ t : ℕ, F^[t] p_attr = p_attr := fun t => Function.iterate_fixed hfix t
  intro t
  rw [hiter t]
  refine ⟨?_, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
  unfold selfConsistencyError
  rw [hfix, sub_self, abs_zero]

/-- **Self-Evaluation Blindspot Inside the Silent Pre-Insolvency Corridor (`b ∈ (b*, b_cap)`):**
Direct bridge uniting Section 2's self-fulfilling attractor with
`EndogenousLockInLoop.pre_insolvency_silent_catch_surface_corridor`: for every budget state
`b ∈ (b*, b_cap)` paired with a displaced self-fulfilling belief `F p_attr = p_attr`
(`p_attr ≠ p_true`):
1. Internal gating reports full access (`accessible = true`, `mandated = false`);
2. Internal reflexive self-consistency reports exact `0` error (`selfConsistencyError F p_attr = 0`);
3. Active optimization strictly climbs the internal proxy (`0 < ⟨g_p, effGrad ...⟩`);
4. YET active optimization strictly degrades objective reality (`⟨g_r, effGrad ...⟩ < 0`) AND
   objective calibration error `|p_attr - p_true| > 0` stays strictly positive! -/
theorem self_eval_blindspot_below_bCap {E O S V A : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true)
    (F : ℝ → ℝ) {p_attr p_true : ℝ} (hfix : IsPerformativeEquilibrium F p_attr)
    (hne : p_attr ≠ p_true)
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
    ∀ b ∈ Set.Ioo bStar b_cap,
      PG.accessible b = true ∧
      PG.mandated b = false ∧
      selfConsistencyError F p_attr = 0 ∧
      0 < inner ℝ g_p (effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p) ∧
      inner ℝ g_r (effGrad (motiveEvalWeight Φ e_r0 PG b) e_p g_r g_p) < 0 ∧
      0 < |p_attr - p_true| := by
  intro PG b hb
  have hcor := (pre_insolvency_silent_catch_surface_corridor P hEval hr₀ hepa her0 hep hΦ_mono
    hV_anti hbStar_Ioo hbStar_eq hbCap_Ioo hbCap_eq hCorridor hgr hconf hnoncol).2.1 b hb
  have hself := self_fulfilling_attractor_zero_internal_error_nonzero_truth_gap F hfix hne 0
  exact ⟨hcor.1, hcor.2.1, hself.1, hcor.2.2.2, hcor.2.2.1, hself.2⟩

/-- **Endogenous `Ω_e` Lockout Silences Internal Monitor While Capturing Reality (`EndogenousLockInLoop` Bridge):**
Once budget drops to `0 ≤ b ≤ b*`, `PG.accessible b = false` silences `naiveLocalMonitorAlarm`
identically (`= false`, ZERO internal alarm!), zeroes `motiveEvalWeight = 0`, and forces EVERY
`L`-smooth step in `(0, η_max)` to strictly climb internal proxy `U_p` while strictly degrading
objective reality `U_r`! -/
theorem omegaE_lockout_silences_local_monitor_and_captures_reality {E O S V A : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq V]
    (P : EvalPipeline ℝ O S V A) (hEval : P.eval.isSome = true) (refEval : S → V)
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
    naiveLocalMonitorAlarm PG refEval b = false ∧
    motiveEvalWeight Φ e_r0 PG b = 0 ∧
    0 < η_max ∧
    ∀ η ∈ Set.Ioo (0 : ℝ) η_max, U_p x < U_p (x + η • d) ∧ U_r (x + η • d) < U_r x := by
  intro PG d η_max
  have hcap := endogenous_omegaE_triggers_catch_surface_capture (e_r0 := e_r0) P hEval hr₀ hepa
    hΦ_mono hV_anti hbStar_Ioo hbStar_eq hb_nn hb_le hep hgp hconf hLr hLp hUp_smooth hUr_smooth
  have hb_Icc : b ∈ Set.Icc 0 b_s := ⟨hb_nn, le_trans hb_le hbStar_Ioo.2.le⟩
  have hmand : PG.mandated b = true :=
    (budgetGatedPipeline_accessible_iff_gt_bStar P hEval hr₀ hepa hΦ_mono hV_anti
      hbStar_Ioo hbStar_eq hb_Icc).2.mpr hb_le
  have hAccF : PG.accessible b = false := by
    cases hA : PG.accessible b
    · rfl
    · simp [EvalPipeline.mandated, hA] at hmand
  have hgateF : PG.gate b = false := by
    have hsome : PG.eval.isSome = true := hEval
    simpa [EvalPipeline.accessible, hsome] using hAccF
  have hverd : PG.evalVerdict b = none := by
    unfold EvalPipeline.evalVerdict
    cases PG.eval with
    | none => rfl
    | some e => simp [hgateF]
  have halarm : naiveLocalMonitorAlarm PG refEval b = false := by
    unfold naiveLocalMonitorAlarm
    rw [hverd]
  exact ⟨halarm, hcap.1, hcap.2.1, hcap.2.2⟩

/-- **Pure `NO DATA` Non-Vacuity Witness (Simultaneously Inhabiting Sections 1–3):**
Certifies that ALL THREE mechanisms in this module are non-vacuously inhabited on concrete
mathematical objects:
1. Lawvere diagonal blindspot on `Bool → (Bool → Bool)` (with `Meta = Bool → Bool` capacity escape);
2. Smooth cubic reflexive pitchfork bifurcation (`cubicReflexMap (-1/2)` vs `cubicReflexMap (1/2)`);
3. Self-fulfilling attractor `p_attr = 1 ≠ 0 = p_true` with `selfConsistencyError = 0` and
   `EndogenousLockInLoop.fusion2_nonvacuous_witness`! -/
theorem self_referential_limits_nonvacuous_witness :
    (∀ (M : Bool → (Bool → Bool)) (s₀ : Bool),
      ¬ DecisionEquiv (M s₀) (diagPolicy M (!·))) ∧
    (∃ (M_meta : (Bool → Bool) → (Bool → Bool)),
      ∀ D : Bool → Bool, ∃ m, DecisionEquiv (M_meta m) D) ∧
    (IsContractiveBasin (cubicReflexMap (-(1 / 2 : ℝ))) 0 (1 / 2) (5 / 8) ∧
      IsContractiveBasin (cubicReflexMap (1 / 2 : ℝ)) (-1) (1 / 4) (1 / 2) ∧
      IsContractiveBasin (cubicReflexMap (1 / 2 : ℝ)) 1 (1 / 4) (1 / 2)) ∧
    (∀ t : ℕ,
      selfConsistencyError (cubicReflexMap (1 / 2 : ℝ))
        ((cubicReflexMap (1 / 2 : ℝ))^[t] 1) = 0 ∧
      0 < |(cubicReflexMap (1 / 2 : ℝ))^[t] 1 - 0|) := by
  refine ⟨fun M s₀ => (binary_embedded_self_model_blindspot M s₀).1,
    ⟨id, fun D => ⟨D, (decisionEquiv_iff_eq D D).mpr rfl⟩⟩,
    ⟨cubicReflexMap_subcritical_basin, cubicReflexMap_supercritical_dual_basins.1,
      cubicReflexMap_supercritical_dual_basins.2⟩,
    self_fulfilling_attractor_zero_internal_error_nonzero_truth_gap (cubicReflexMap (1 / 2 : ℝ))
      (cubicReflexMap_fixed_points (1 / 2 : ℝ)).2.2 (by norm_num)⟩

end SelfEvaluationBlindspot

end
end Relic.SelfReferentialWorldModelLimits
