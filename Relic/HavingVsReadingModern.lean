import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# RELIC 2.0 — Modern Having vs. Reading, Weber Sleep-Lockout & Fossilized EDC (`B2.C2`, `B1.C5`, `B1.C10`)

Layer A substrate-neutral mathematical laws for RELIC 2.0 Phase 3.
Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`,
zero `MindSpec` constants).

## Main Theorems
1. **3-Axis Orthogonal Having-vs-Reading Product Space (`B2C2-O17..O19`, `B2C2-D3`):**
   - `three_axis_noncollapsible_to_binary`: Every binary summary `f : (Bool × Bool × Bool) → Bool`
     collides at least two distinct intermediate modes (pigeonhole over the 8 corners of
     `Location × UpdateMech × AccessPattern`).
   - `intermediate_corners_strictly_separated`: Pure Reading `(false, false, false)`,
     Functional Striation `(false, true, true)`, External Scratchpad `(true, false, false)`,
     and Pure Having `(true, true, true)` are pairwise distinct.
2. **Functional Striation Loaded Mimicry vs. Context-Clear Separation (`B2C2-O20`, `B2C2-N30`):**
   - `functional_striation_loaded_mimicry_vs_clear_separation`: A frozen-substrate Functional
     Striation system (`θ = θ₀`, routing modulated only by loaded context `c`) matches any
     Having system's output identically while `c = c₁` remains loaded (`reading c₁ = having c₁`),
     yet collapses back to exact zero shift under context clear (`reading c₀ - θ₀ = 0`) whereas
     persistent substrate modification preserves strictly nonzero post-clear shift
     (`having c₀ - θ₀ ≠ 0`).
   - `external_scratchpad_reload_vs_native_split`: An external scratchpad reader (`(true,false,false)`)
     preserves shift if and only if explicitly reloaded (`reload = true`), separating it from
     native Having (`(true,true,true)`).
3. **Weber Continuous-Grazing Sleep-Lockout & Bursty Feast-Rest Escape (`STRESS-1` Formalization):**
   - `weber_continuous_grazing_ceiling_lt_half`: Under positive Weber floor `eps > 0` and
     continuous constant grazing `raw_pay = bar_pay = C ≥ 0`, normalized payoff
     `C / (eps + 2 * C) < 1 / 2` strictly, regardless of how large `C` is.
   - `weber_continuous_grazing_locks_b_below_quarter`: With `r_pay = 1/2`, `kb = 1/2`,
     `effort ≥ 1`, and continuous-grazing payoff `p < 1/2`, every nonnegative equilibrium `b`
     satisfying `b / (b + 1/2) ≤ (1/2) * p` obeys `b < 1/6 < 1/4` and `max (b - 1/4) 0 = 0`,
     strictly locking out sated sleep consolidation (`s_gate = 0`).
   - `weber_bursty_feast_breaks_half_ceiling`: A bursty feast pulse `C > eps + bar_pay`
     strictly breaks the `1/2` Weber ceiling (`1/2 < C / (eps + bar_pay + C)`).
4. **Conserved Fossilized `EDC` Terrain Mediation (`B1C10-C09`, `R2L-010`):**
   - `fossilized_edc_conservation_mediated_shift`: Nonzero conserved spatial deposit `delta_E ≠ 0`
     alters shared terrain `E_end = E₀ + delta_E ≠ E₀` across disjoint lifespans without direct
     weight coupling.
   - `fossilized_edc_two_cell_relocation_conserves_mass`: Moving `m > 0` conserved matter from
     cell 0 to cell 1 preserves exact total mass while inducing L1 terrain rearrangement `2 * m > 0`.
-/

namespace Relic.HavingVsReadingModern

section ThreeAxisProductSpace

/-- Canonical 3-axis coordinate `(location_substrate, update_automatic, access_native)` (`B2C2-O17..O19`). -/
abbrev EpistemicMode := Bool × Bool × Bool

def modePureReading : EpistemicMode := (false, false, false)
def modeFunctionalStriation : EpistemicMode := (false, true, true)
def modeExternalScratchpad : EpistemicMode := (true, false, false)
def modePureHaving : EpistemicMode := (true, true, true)

/-- **Non-Collapsibility of the 3-Axis Having-vs-Reading Space (`B2C2-D3`):**
Every single binary classifier `f : EpistemicMode → Bool` collapses at least two distinct
modes of `(Location, UpdateMech, AccessPattern)`. -/
theorem three_axis_noncollapsible_to_binary (f : (Bool × Bool × Bool) → Bool) :
    ∃ m₁ m₂ : Bool × Bool × Bool, m₁ ≠ m₂ ∧ f m₁ = f m₂ := by
  by_cases h1 : f modePureReading = f modeFunctionalStriation
  · exact ⟨modePureReading, modeFunctionalStriation, by decide, h1⟩
  · by_cases h2 : f modePureReading = f modePureHaving
    · exact ⟨modePureReading, modePureHaving, by decide, h2⟩
    · refine ⟨modeFunctionalStriation, modePureHaving, by decide, ?_⟩
      cases hfr : f modePureReading <;> cases hfs : f modeFunctionalStriation <;> cases hfh : f modePureHaving <;>
        simp_all

/-- The four landmark epistemic modes (`Pure Reading`, `Functional Striation`,
`External Scratchpad`, `Pure Having`) are pairwise distinct corners of `{0,1}^3`. -/
theorem intermediate_corners_strictly_separated :
    modePureReading ≠ modeFunctionalStriation ∧
    modePureReading ≠ modeExternalScratchpad ∧
    modePureReading ≠ modePureHaving ∧
    modeFunctionalStriation ≠ modeExternalScratchpad ∧
    modeFunctionalStriation ≠ modePureHaving ∧
    modeExternalScratchpad ≠ modePureHaving := by
  decide

end ThreeAxisProductSpace

section FunctionalStriationVsHaving

/-- **Functional Striation Loaded Mimicry vs. Context-Clear Separation (`B2C2-O20`, `B2C2-N30`):**
While experience context `c₁ ≠ c₀` remains loaded, a frozen-substrate Functional Striation
router (`θ = θ₀`) matches any modified-substrate Having system (`θ = θ₁ ≠ θ₀`) identically
(`reading c₁ = having c₁`). The instant context is cleared (`c ↦ c₀`), Functional Striation
collapses back to exact `0` shift (`reading c₀ - θ₀ = 0`) while Having preserves nonzero shift
(`having c₀ - θ₀ ≠ 0`). -/
theorem functional_striation_loaded_mimicry_vs_clear_separation
    (θ₀ θ₁ c₀ c₁ : ℝ) (hθ : θ₁ ≠ θ₀) (hc : c₁ ≠ c₀) :
    let reading := fun (c : ℝ) => θ₀ + (θ₁ - θ₀) * ((c - c₀) / (c₁ - c₀))
    let having := fun (_ : ℝ) => θ₁
    reading c₁ = having c₁ ∧ reading c₀ - θ₀ = 0 ∧ having c₀ - θ₀ ≠ 0 := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr hc
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [div_self hsub]
    ring
  · dsimp only
    simp
  · dsimp only
    exact sub_ne_zero.mpr hθ

/-- **External Scratchpad Reload-vs-Native Split (`(1, 0, 0)` vs. `(1, 1, 1)`):**
An external-scratchpad reader (`θ = θ₀`, disk record `δ ≠ 0`) preserves post-clear shift
if and only if the host explicitly reloads the scratchpad (`reload = true`), collapsing to
exact `0` under native-only access (`reload = false`). -/
theorem external_scratchpad_reload_vs_native_split (θ₀ δ : ℝ) (hδ : δ ≠ 0) :
    let scratchpad := fun (explicit_reload : Bool) => if explicit_reload then θ₀ + δ else θ₀
    (scratchpad true - θ₀ ≠ 0) ∧ (scratchpad false - θ₀ = 0) := by
  refine ⟨?_, ?_⟩
  · simpa using hδ
  · simp

end FunctionalStriationVsHaving

section WeberSleepLockout

/-- **Continuous-Grazing Weber Adaptation Ceiling (`STRESS-1` Diagnosis):**
Under scale-free Weber normalization with floor `eps > 0` and continuous constant grazing
`raw_pay = bar_pay = C ≥ 0`, normalized payoff `C / (eps + 2 * C)` is strictly bounded
below `1 / 2`, regardless of how large `C` (or habitat regeneration `rho_reg`) is! -/
theorem weber_continuous_grazing_ceiling_lt_half
    (eps C : ℝ) (heps : 0 < eps) (hC : 0 ≤ C) :
    C / (eps + 2 * C) < 1 / 2 := by
  have hden : 0 < eps + 2 * C := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **Continuous-Grazing Equilibrium Locks `b* < 1/6 < 1/4` (`s_gate = 0`):**
With `r_pay = 1/2`, `kb = 1/2`, `effort ≥ 1`, and continuous-grazing Weber payoff `p < 1/2`,
every nonnegative metabolic equilibrium `b` satisfying `b / (b + 1/2) ≤ (1/2) * p` obeys
`b < 1/4` and `max (b - 1/4) 0 = 0`, strictly locking out sated sleep consolidation! -/
theorem weber_continuous_grazing_locks_b_below_quarter
    (b p : ℝ) (hb : 0 ≤ b) (hp : p < 1 / 2)
    (heq : b / (b + 1 / 2) ≤ (1 / 2) * p) :
    b < 1 / 4 ∧ max (b - 1 / 4) 0 = 0 := by
  have hden : 0 < b + 1 / 2 := by linarith
  have h1 : b / (b + 1 / 2) < 1 / 4 := by linarith
  have h2 : b < (1 / 4) * (b + 1 / 2) := (div_lt_iff₀ hden).mp h1
  have hb_lt_sixth : b < 1 / 6 := by linarith
  have hb_lt_quarter : b < 1 / 4 := by linarith
  refine ⟨hb_lt_quarter, ?_⟩
  exact max_eq_right (by linarith)

/-- **Bursty Feast-Then-Rest Escape Law:**
When a bursty feast pulse `raw_pay = C` exceeds `eps + bar_pay` (achieved after fasting/rest
drives `bar_pay` down), Weber normalized payoff `C / (eps + bar_pay + C)` strictly exceeds `1/2`,
breaking the continuous-grazing ceiling! -/
theorem weber_bursty_feast_breaks_half_ceiling
    (eps bar_pay C : ℝ) (heps : 0 < eps) (hbar : 0 ≤ bar_pay) (hburst : eps + bar_pay < C) :
    1 / 2 < C / (eps + bar_pay + C) := by
  have hden : 0 < eps + bar_pay + C := by linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  linarith

end WeberSleepLockout

section FossilizedEDCTerrain

/-- **Conserved Fossilized `EDC` Terrain Mediation (`B1C10-C09`, `R2L-010`):**
Any nonzero physical deposit `delta_E ≠ 0` by an elder strictly shifts the shared terrain
`E_end = E₀ + delta_E` seen by a successor entering after the elder exits (`0` weight copying). -/
theorem fossilized_edc_conservation_mediated_shift
    (E₀ E_end delta_E : ℝ) (hcons : E_end = E₀ + delta_E) (hE : delta_E ≠ 0) :
    E_end ≠ E₀ ∧ (E_end - E₀ = delta_E) := by
  subst hcons
  refine ⟨?_, by ring⟩
  intro h
  apply hE
  linarith

/-- **Conserved Two-Cell Spatial Relocation:**
Transporting `m > 0` conserved spatial matter from cell `0` to cell `1` (`(a, b) ↦ (a - m, b + m)`)
preserves exact total mass (`(a - m) + (b + m) = a + b`) while creating strictly positive
L1 fossilized terrain rearrangement `|(a - m) - a| + |(b + m) - b| = 2 * m > 0`. -/
theorem fossilized_edc_two_cell_relocation_conserves_mass
    (a b m : ℝ) (hm : 0 < m) :
    ((a - m) + (b + m) = a + b) ∧
    (|(a - m) - a| + |(b + m) - b| = 2 * m) ∧
    (0 < |(a - m) - a| + |(b + m) - b|) := by
  have h1 : (a - m) - a = -m := by ring
  have h2 : (b + m) - b = m := by ring
  rw [h1, h2, abs_neg, abs_of_pos hm]
  refine ⟨by ring, by ring, by linarith⟩

end FossilizedEDCTerrain

end Relic.HavingVsReadingModern
