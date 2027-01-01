import Mathlib
import EconomicNetworks.SelfReference.FederationSheafEpistemics

/-!
# Modern Federation Foundations (`RELIC 2.0`, `B1.C9`, `B3.C6–C9`, `B4.C19`)

Machine-checked (`0 sorry`, 3 standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent) formalization closing the Chapter 9 Corpus Review ambiguities
(`relic2/plans/phase2_fed/`, `relic2/LEDGER.md`), paired with
`EconomicNetworks.SelfReference.FederationSheafEpistemics` and
`tools/atlas_tools/recovered/federation_lens.py`:

1. **`N = 2` Conditioned Collective Transition vs. Additive / Common-Cause Aggregation (`B1C9-C07..C08`, `B1C9-B03`):**
   - `mobiusInteraction2_additive_zero`: any additive 2-agent aggregation `Y(a, b) = f a + g b`
     has exact `0` order-2 Möbius interaction `Y 11 - Y 10 - Y 01 + Y 00 = 0`.
   - `mobiusInteraction2_unilateral_zero`: any unilateral / common-cause transition depending on
     at most one member has exact `0` interaction excess.
   - `n2_conditioned_interaction_separates_additive`: Stag-Hunt / AND collective transitions
     achieve strictly nonzero interaction excess (`1 ≠ 0`), fixing the minimal `N = 2` existence bar.
2. **`N ≥ 3` Pairwise-Satisfiable Yet Jointly Infeasible `FD1` Gap (`B1C9-C05`, `B1C9-B03`):**
   - `n3_pairwise_satisfiable_jointly_infeasible`: proves that pairwise inequality constraints on
     `Fin 3 → Bool` are satisfiable on every 2-member subset yet admit NO 3-member global section,
     rigorously locating the first pairwise-vs-joint `FD1` gap at `N = 3`.
3. **Internal `FD1` Consistency vs. External `V_F` Ground Truth & Shared Blind Spots (`B1C9-C09`, `B1C9-C10`, `B1C9-C26`):**
   - `fd1_coherence_independent_of_vf_truth`: unanimous wrong beliefs satisfy exact `FD1`
     consistency (`∀ i j, b i - b j = 0`) while incurring `2|gt| > 0` external `V_F` error
     (**Collective Hallucination**).
   - `shared_blind_spot_universal_floor`: any query coordinate invisible to all `N` members
     forces every weighted member aggregation to incur error `|gt| > 0`.
   - `third_chart_strict_blind_spot_rescue` & `redundant_third_chart_no_rescue`: three overlapping
     partial-observability charts on `Fin 4` close every dyadic blind spot (`1 → 0`) while a
     duplicated 3rd chart leaves the blind spot open (`B1C9-C27`, `B1C9-D03`).
4. **3-Cycle Cutset Suppression Amplification (`B1C9-C25`):**
   - `cycle3_harmonic_energy_lower_bound`: on a 3-cycle with unit edge 1-cochain `ω = (1, 1, 1)`,
     every potential `φ : Fin 3 → ℝ` incurs total residual energy `≥ 3` (attained at `φ = 0`).
   - `cycle3_cutset_zero_observed_nonzero_hidden`: suppressing edge `(2, 0)` permits exact `0`
     observed residual (`φ = ![0, 1, 2]`) while concentrating `9 = 3 × 3` hidden residual on the
     suppressed edge (**exact `3×` cutset amplification**).
-/

namespace Relic.FederationModern

set_option autoImplicit false

open scoped BigOperators
open EconomicNetworks.SelfReference.FederationSheafEpistemics

/-! ## Section 1: `N = 2` Conditioned Collective Transition Bar (`B1C9-C07..C08`) -/

section ConditionedTransition

/-- Order-2 counterfactual Möbius/Harsanyi interaction excess `Y(T,T) - Y(T,F) - Y(F,T) + Y(F,F)`. -/
def mobiusInteraction2 (Y : Bool → Bool → ℝ) : ℝ :=
  Y true true - Y true false - Y false true + Y false false

/-- Any additive 2-agent aggregation `Y(a, b) = f a + g b` has identically `0` interaction excess. -/
theorem mobiusInteraction2_additive_zero (f g : Bool → ℝ) :
    mobiusInteraction2 (fun a b => f a + g b) = 0 := by
  unfold mobiusInteraction2
  ring

/-- Any unilateral transition depending only on agent `A` has identically `0` interaction excess. -/
theorem mobiusInteraction2_unilateral_A_zero (f : Bool → ℝ) :
    mobiusInteraction2 (fun a _ => f a) = 0 := by
  unfold mobiusInteraction2
  ring

/-- Any unilateral transition depending only on agent `B` has identically `0` interaction excess. -/
theorem mobiusInteraction2_unilateral_B_zero (g : Bool → ℝ) :
    mobiusInteraction2 (fun _ b => g b) = 0 := by
  unfold mobiusInteraction2
  ring

/-- **Minimal `N = 2` Conditioned Transition Separation (`B1C9-C07..C08`):**
Additive sums have zero interaction excess, while a genuine Stag-Hunt / AND collective transition
(`Y true true = 1`, `0` otherwise) has nonzero interaction excess (`1 ≠ 0`). -/
theorem n2_conditioned_interaction_separates_additive (f g : Bool → ℝ) :
    ((f true + g true) - (f true + g false) - (f false + g true) + (f false + g false) = 0) ∧
    (∃ Y : Bool → Bool → ℝ,
      Y true true - Y true false - Y false true + Y false false ≠ 0) := by
  refine ⟨by ring, ⟨fun a b => if a && b then (1 : ℝ) else 0, by norm_num⟩⟩

end ConditionedTransition

/-! ## Section 2: `N ≥ 3` Pairwise-vs-Joint `FD1` Feasibility Gap (`B1C9-C05`) -/

section PairwiseVsJoint

/-- **`N = 3` First Pairwise-vs-Joint `FD1` Gap (`B1C9-C05`, `B1C9-B03`):**
Pairwise incompatibility (`x i ≠ x j`) over `Bool` is satisfiable on every 2-member subset of
`Fin 3`, yet admits NO 3-member global section satisfying all three edges simultaneously. -/
theorem n3_pairwise_satisfiable_jointly_infeasible :
    (∀ i j : Fin 3, i ≠ j → ∃ x : Fin 3 → Bool, x i ≠ x j) ∧
    (∀ x : Fin 3 → Bool, ¬(x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0)) := by
  constructor
  · intro i j hij
    refine ⟨fun k => decide (k = i), ?_⟩
    simp [hij.symm]
  · intro x ⟨h01, h12, h20⟩
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp_all

end PairwiseVsJoint

/-! ## Section 3: `FD1` Coherence vs. External `V_F`, Blind Spots & 3rd-Chart Rescue -/

section EpistemicSeparation

/-- **Collective Hallucination (`B1C9-C09`, `B1C9-C26`):**
For any `n` and nonzero ground truth `gt ≠ 0`, unanimous wrong beliefs `b_i = -gt` achieve
exact `0` internal `FD1` disagreement (`∀ i j, b i - b j = 0`) while every member suffers
strictly positive external `V_F` error `|b i - gt| = 2|gt| > 0`. -/
theorem fd1_coherence_independent_of_vf_truth (n : ℕ) (gt : ℝ) (hgt : gt ≠ 0) :
    let b : Fin n → ℝ := fun _ => -gt
    (∀ i j : Fin n, b i - b j = 0) ∧
    (∀ i : Fin n, |b i - gt| = 2 * |gt| ∧ 0 < |b i - gt|) := by
  intro b
  refine ⟨fun _ _ => by simp [b], fun _ => ?_⟩
  have heq : -gt - gt = -(2 * gt) := by ring
  have habs : |-gt - gt| = 2 * |gt| := by
    rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨habs, by rw [habs]; exact mul_pos (by norm_num) (abs_pos.mpr hgt)⟩

/-- **Universal Shared Blind-Spot Error Floor (`B1C9-C10`):**
If every member has zero observation (`0`) on a coordinate with `gt ≠ 0`, then EVERY linear
weighted aggregation `∑ w_i * 0` incurs unavoidable error `|gt| > 0`. -/
theorem shared_blind_spot_universal_floor {n : ℕ} (w : Fin n → ℝ) (gt : ℝ) (hgt : gt ≠ 0) :
    |(∑ i : Fin n, w i * (0 : ℝ)) - gt| = |gt| ∧
      0 < |(∑ i : Fin n, w i * (0 : ℝ)) - gt| := by
  have hsum : (∑ i : Fin n, w i * (0 : ℝ)) = 0 := by simp
  rw [hsum, zero_sub, abs_neg]
  exact ⟨rfl, abs_pos.mpr hgt⟩

/-- Canonical 3-member overlapping partial-observability mask on `Fin 4` sharing anchor `0`:
`m 0 = [T,T,F,F]`, `m 1 = [T,F,T,F]`, `m 2 = [T,F,F,T]`. -/
def threeChartOverlapMask : Fin 3 → Fin 4 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨2, _⟩ => true
  | ⟨2, _⟩, ⟨0, _⟩ => true
  | ⟨2, _⟩, ⟨3, _⟩ => true
  | _, _ => false

/-- **Strict 3rd-Chart Blind-Spot Rescue (`B1C9-C27`, `B1C9-D03`):**
On `threeChartOverlapMask`, every pair shares anchor `0`, every dyad `(i, j)` leaves at least one
coordinate blind (`m i q = false ∧ m j q = false`), yet the full `N = 3` union covers ALL 4
coordinates with zero shared blind spots. -/
theorem third_chart_strict_blind_spot_rescue :
    ∃ m : Fin 3 → Fin 4 → Bool,
      (∀ i j : Fin 3, m i 0 = true ∧ m j 0 = true) ∧
      (∀ i j : Fin 3, ∃ q : Fin 4, m i q = false ∧ m j q = false) ∧
      (∀ q : Fin 4, ∃ i : Fin 3, m i q = true) := by
  refine ⟨threeChartOverlapMask, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  · intro q
    fin_cases q
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

/-- **Redundant 3rd Chart Fails to Rescue (`B1C9-D03`):**
If a 3rd member duplicates member 0's mask (`m 2 = m 0`), any coordinate blind to `{0, 1}`
remains universally blind across all 3 members. -/
theorem redundant_third_chart_no_rescue
    (m : Fin 3 → Fin 4 → Bool) (hdup : m 2 = m 0)
    (q : Fin 4) (h0 : m 0 q = false) (h1 : m 1 q = false) :
    ∀ i : Fin 3, m i q = false := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · simp [hdup, h0]

end EpistemicSeparation

/-! ## Section 4: 3-Cycle Cutset Suppression Amplification (`B1C9-C25`) -/

section CycleCutsetSuppression

/-- **3-Cycle Harmonic Energy Floor:**
For the unit cyclic 1-cochain `ω = (1, 1, 1)` on a 3-cycle, EVERY global potential
`φ : Fin 3 → ℝ` incurs total squared residual at least `3` (exact harmonic floor `‖h‖² = 3`,
attained at `φ = 0`). -/
theorem cycle3_harmonic_energy_lower_bound (φ : Fin 3 → ℝ) :
    (3 : ℝ) ≤
      (1 - (φ 1 - φ 0)) ^ 2 + (1 - (φ 2 - φ 1)) ^ 2 + (1 - (φ 0 - φ 2)) ^ 2 := by
  have hid :
      3 * ((1 - (φ 1 - φ 0)) ^ 2 + (1 - (φ 2 - φ 1)) ^ 2 + (1 - (φ 0 - φ 2)) ^ 2) - 9 =
        ((1 - (φ 1 - φ 0)) - (1 - (φ 2 - φ 1))) ^ 2 +
        ((1 - (φ 2 - φ 1)) - (1 - (φ 0 - φ 2))) ^ 2 +
        ((1 - (φ 0 - φ 2)) - (1 - (φ 1 - φ 0))) ^ 2 := by
    ring
  have hnn :
      0 ≤ ((1 - (φ 1 - φ 0)) - (1 - (φ 2 - φ 1))) ^ 2 +
          ((1 - (φ 2 - φ 1)) - (1 - (φ 0 - φ 2))) ^ 2 +
          ((1 - (φ 0 - φ 2)) - (1 - (φ 1 - φ 0))) ^ 2 := by
    positivity
  linarith

/-- **3-Cycle Cutset Suppression Amplification (`B1C9-C25`, Exact `3×` Hidden Blowup):**
Suppressing edge `(2, 0)` on the unit 3-cycle allows exact `0` residual on both observed edges
(`φ = ![0, 1, 2]`), while concentrating hidden squared residual `9 = 3 × 3` on the suppressed
edge (`3×` the true harmonic floor `3`). -/
theorem cycle3_cutset_zero_observed_nonzero_hidden :
    ∃ φ : Fin 3 → ℝ,
      (φ 1 - φ 0 = 1) ∧
      (φ 2 - φ 1 = 1) ∧
      ((1 - (φ 0 - φ 2)) ^ 2 = 9) := by
  refine ⟨![0, 1, 2], ?_, ?_, ?_⟩ <;> (simp; try norm_num)

end CycleCutsetSuppression

end Relic.FederationModern
