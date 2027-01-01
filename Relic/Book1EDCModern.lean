import Mathlib

/-!
# Book 1, Chapter 10 (`The Operational Environment`) — Formal Layer A Laws (`RELIC 2.0`)

Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent) formalization of the Layer A structural laws of
**Book 1, Chapter 10: The Operational Environment** (formerly *EDC and Cross-Layer Fields*
in RELIC 1.0), complementing `Relic.HavingVsReadingModern`
(`fossilized_edc_conservation_mediated_shift`, `fossilized_edc_two_cell_relocation_conserves_mass`,
`weber_continuous_grazing_locks_b_below_quarter`):

1. **Maintenance Deficit Finite-Horizon Halt vs. Replenishment Viability (`B1C10-C14..C16`):**
   - `maintenance_deficit_halts_vs_replenishment_persists`: under net deficit `rIn < Cm`,
     repeated maintenance windows strictly drive any finite initial budget `B0` below `Bhalt`
     in finite time; under `Cm ≤ rIn`, budget stays `≥ Bhalt` for all `t : ℕ`.
2. **Forced Proximity Cost Inversion & Infinite-Exit Elimination (`B1C10-C19..C20`):**
   - `forced_proximity_cost_inversion_and_infinite_exit`: over `WithTop ℝ`, raising exit cost
     above finite reconfiguration cost `cReconf` strictly inverts optimal route selection from
     exit to reconfiguration, and `cExit = ⊤` is infeasible under every finite budget `B : ℝ`.
3. **Positive Gain Modulation Support & Order Invariance (`B1C10-C25`):**
   - `positive_gain_modulation_preserves_support_and_order`: scaling route costs by any positive
     gain `a > 0` preserves exact reachability support (`≠ ⊤`) and strict finite-cost ordering
     (`<`) without creating or destroying topological regions.
4. **Observation-Channel Mediation & Slice-Relative Grounding Independence (`B1C10-C05..C07`, `C27`):**
   - `observation_channel_mediation`: updates mediated strictly through sensory map `π : E → O`
     collapse on every kernel pair `π e₁ = π e₂`, whereas distinct percepts admit a separating test.
   - `slice_relative_grounding_independence`: exact correspondence on slice `σ₁` implies zero
     correspondence guarantee on any disjoint nonempty slice `σ₂`.
5. **Two-Timescale Causal Coupling & `Ω`-Actuation Refutation (`B1C10-C22..C23`, `C31`, `B10`):**
   - `omega_actuation_modifies_environment_without_learning`: causal two-timescale recursion
     is well-defined with zero simultaneous circularity, and an agent whose internal state stays
     completely frozen (`∀ t, s_t = s₀`, zero reflective learning) can still strictly modify the
     operational environment `E_ont` in `1` step — refuting RELIC 1.0's claim that `Ω`-activity
     cannot modify `EDC`.
-/

namespace Relic.Book1EDCModern

set_option autoImplicit false

/-! ## Section 1: Maintenance Deficit Halt vs. Replenishment Viability (`B1C10-C14..C16`) -/

section MaintenanceDrift

/-- **Maintenance Deficit Finite-Horizon Halt vs. Replenishment Viability (`B1C10-C14..C16`):**
Starting from any viable initial budget `Bhalt ≤ B0`, net deficit `rIn < Cm` drives the linear
maintenance-window budget strictly below `Bhalt` for all sufficiently large `t ≥ T`, whereas
`Cm ≤ rIn` preserves `Bhalt ≤ B(t)` for every `t : ℕ`. -/
theorem maintenance_deficit_halts_vs_replenishment_persists
    (B0 Bhalt rIn Cm : ℝ) (hinit : Bhalt ≤ B0) :
    (rIn < Cm → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → B0 + (t : ℝ) * (rIn - Cm) < Bhalt) ∧
    (Cm ≤ rIn → ∀ t : ℕ, Bhalt ≤ B0 + (t : ℝ) * (rIn - Cm)) := by
  constructor
  · intro hdef
    have hgap : 0 < Cm - rIn := by linarith
    rcases exists_nat_gt ((B0 - Bhalt) / (Cm - rIn)) with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    intro t ht
    have ht_real : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have hlt : (B0 - Bhalt) / (Cm - rIn) < (t : ℝ) := lt_of_lt_of_le hT ht_real
    have hmul : B0 - Bhalt < (t : ℝ) * (Cm - rIn) := (div_lt_iff₀ hgap).mp hlt
    linarith
  · intro hrep t
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hdiff_nn : 0 ≤ rIn - Cm := by linarith
    have hprod_nn : 0 ≤ (t : ℝ) * (rIn - Cm) := mul_nonneg ht_nn hdiff_nn
    linarith

end MaintenanceDrift

/-! ## Section 2: Forced Proximity Cost Inversion & Infinite Exit (`B1C10-C19..C20`) -/

section ForcedProximity

/-- **Forced Proximity Cost Inversion & Infinite-Exit Elimination (`B1C10-C19..C20`):**
Over extended reals `WithTop ℝ`, for any finite reconfiguration cost `cReconf`:
1. When exit cost sits below `cReconf`, minimum-cost selection chooses exit;
2. Raising exit cost strictly above `cReconf` inverts minimum-cost selection to reconfiguration;
3. Setting exit cost to `⊤` (hard forced proximity) makes exit infeasible under every finite
   budget `B : ℝ`. -/
theorem forced_proximity_cost_inversion_and_infinite_exit (cReconf : ℝ) :
    (∃ cExitLow : WithTop ℝ,
      cExitLow < (cReconf : WithTop ℝ) ∧ min cExitLow (cReconf : WithTop ℝ) = cExitLow) ∧
    (∀ cExitHigh : WithTop ℝ,
      (cReconf : WithTop ℝ) < cExitHigh → min cExitHigh (cReconf : WithTop ℝ) = (cReconf : WithTop ℝ)) ∧
    (∀ B : ℝ, ¬ ((⊤ : WithTop ℝ) ≤ (B : WithTop ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨((cReconf - 1 : ℝ) : WithTop ℝ), ?_, ?_⟩
    · exact WithTop.coe_lt_coe.mpr (by linarith)
    · exact min_eq_left (le_of_lt (WithTop.coe_lt_coe.mpr (by linarith)))
  · intro cExitHigh hlt
    exact min_eq_right (le_of_lt hlt)
  · intro B hle
    exact WithTop.top_ne_coe (le_antisymm hle le_top)

end ForcedProximity

/-! ## Section 3: Positive Gain Modulation Support & Order Invariance (`B1C10-C25`) -/

section GainModulation

/-- Positive scalar gain modulation on extended-real route costs, fixing `⊤ ↦ ⊤`. -/
def scaleWithTop (a : ℝ) : WithTop ℝ → WithTop ℝ
  | ⊤ => ⊤
  | (r : ℝ) => ((a * r : ℝ) : WithTop ℝ)

/-- **No-New-Territory Gain Modulation Law (`B1C10-C25`):**
Scaling transition costs by any strictly positive modulation gain `a > 0` preserves exact
reachability support (`c x ≠ ⊤`) and strict route ordering (`c x < c y`), demonstrating that
global modulation fields reshape traversal steepness without creating or destroying regions. -/
theorem positive_gain_modulation_preserves_support_and_order {α : Type*}
    (c : α → WithTop ℝ) (a : ℝ) (ha : 0 < a) :
    (∀ x : α, scaleWithTop a (c x) ≠ ⊤ ↔ c x ≠ ⊤) ∧
    (∀ x y : α, c x < c y ↔ scaleWithTop a (c x) < scaleWithTop a (c y)) := by
  constructor
  · intro x
    cases hcx : c x with
    | top => simp only [scaleWithTop, ne_eq, not_true_eq_false]
    | coe r => simp only [scaleWithTop, ne_eq, WithTop.coe_ne_top, not_false_eq_true]
  · intro x y
    cases hcx : c x with
    | top =>
        cases hcy : c y with
        | top => simp only [scaleWithTop, lt_self_iff_false]
        | coe r => simp only [scaleWithTop, not_top_lt]
    | coe r₁ =>
        cases hcy : c y with
        | top => simp only [scaleWithTop, WithTop.coe_lt_top]
        | coe r₂ =>
            simp only [scaleWithTop, WithTop.coe_lt_coe]
            constructor
            · intro hlt
              exact mul_lt_mul_of_pos_left hlt ha
            · intro hlt
              exact lt_of_mul_lt_mul_left hlt (le_of_lt ha)

end GainModulation

/-! ## Section 4: Observation-Channel Mediation & Slice Independence (`B1C10-C05..C07`, `C27`) -/

section ObservationAndSlices

/-- **Observation-Channel Mediation (`B1C10-C27`):**
Because internal representation updates depend on the operational environment strictly through
sensory map `π : E → O`, kernel pairs (`π e₁ = π e₂`) induce identical updates across all
update rules, whereas distinct percepts (`π e₁ ≠ π e₂`) admit a separating test. -/
theorem observation_channel_mediation {E O Rep : Type*}
    (π : E → O) (e₁ e₂ : E) :
    (π e₁ = π e₂ → ∀ (upd : Rep → O → Rep) (r : Rep), upd r (π e₁) = upd r (π e₂)) ∧
    (π e₁ ≠ π e₂ → ∃ d : O → Bool, d (π e₁) ≠ d (π e₂)) := by
  classical
  constructor
  · intro hπ upd r
    rw [hπ]
  · intro hne
    refine ⟨fun o => decide (o = π e₁), ?_⟩
    simp [Ne.symm hne]

/-- **Slice-Relative Grounding Independence (`B1C10-C05..C07`, `B1C10-D01`):**
For any two disjoint nonempty context slices `σ₁, σ₂`, exact correspondence on `σ₁`
(`Vrep ∩ σ₁ = Eont ∩ σ₁`) places zero constraint on correspondence over `σ₂`. -/
theorem slice_relative_grounding_independence {X : Type*}
    (σ₁ σ₂ : Set X) (hdisj : Disjoint σ₁ σ₂) (h1 : σ₁.Nonempty) (h2 : σ₂.Nonempty) :
    ∃ Vrep Eont : Set X, Vrep ∩ σ₁ = Eont ∩ σ₁ ∧ Vrep ∩ σ₂ ≠ Eont ∩ σ₂ := by
  let _ := h1
  refine ⟨σ₁, σ₁ ∪ σ₂, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      exact ⟨Or.inl hx.1, hx.2⟩
    · intro hx
      exact ⟨hx.2, hx.2⟩
  · rcases h2 with ⟨x₂, hx₂⟩
    intro heq
    have hmem : x₂ ∈ (σ₁ ∪ σ₂) ∩ σ₂ := ⟨Or.inr hx₂, hx₂⟩
    rw [← heq] at hmem
    exact Set.disjoint_left.mp hdisj hmem.1 hmem.2

end ObservationAndSlices

/-! ## Section 5: Two-Timescale Causal Coupling & `Ω`-Actuation (`B1C10-C22..C23`, `C31`, `B10`) -/

section TwoTimescaleAndOmegaActuation

/-- Causal discrete-time two-timescale coupled recursion: fast agent update reads current `e`,
while environment update acts causally on current agent state `s` (zero simultaneous loop). -/
def twoTimescaleTraj {S E : Type*}
    (stepS : S → E → S) (stepE : E → S → E) : ℕ → S × E → S × E
  | 0, p => p
  | k + 1, p =>
      let q := twoTimescaleTraj stepS stepE k p
      (stepS q.1 q.2, stepE q.2 q.1)

/-- **`Ω`-Actuation Modifies the Operational Environment Without Reflective Learning
(`B1C10-C22..C23`, `C31`, repairing `B1C10-B10`):**
In a well-defined causal two-timescale system, an agent with completely frozen internal state
(`∀ t, s_t = s₀`, modeling zero `R`-path learning / pure `Ω`-actuation) can still strictly
modify the operational environment `E_ont` in `1` step (`e₁ ≠ e₀`). -/
theorem omega_actuation_modifies_environment_without_learning :
    ∃ (S E : Type) (stepS : S → E → S) (stepE : E → S → E) (s₀ : S) (e₀ : E),
      (∀ t : ℕ, (twoTimescaleTraj stepS stepE t (s₀, e₀)).1 = s₀) ∧
      (twoTimescaleTraj stepS stepE 1 (s₀, e₀)).2 ≠ e₀ := by
  refine ⟨Unit, ℤ, fun s _ => s, fun e _ => e + 1, (), 0, ?_, ?_⟩
  · intro t
    rfl
  · decide

end TwoTimescaleAndOmegaActuation

end Relic.Book1EDCModern
