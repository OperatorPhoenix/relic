import Mathlib
import Relic.Foundations.DecisionNerveCore

/-!
# Decision/RDT Equivalence & Contractive Behavioral Basin Core

Pure Mathlib foundation leaf extracted for `Relic`.
-/

namespace Relic.Foundations.SelfRefBasinAndRDTCore

open scoped BigOperators
open Finset Filter Topology Metric
open Relic.Foundations.DecisionNerveCore

noncomputable section

/-- Level 3 (`Decision`): identical `DecisionCell` partition for every label `y : L`. -/
def DecisionEquiv {X L : Type*} (D₁ D₂ : X → L) : Prop :=
  ∀ y : L, DecisionCell D₁ y = DecisionCell D₂ y

/-- Level 4 (`RDT`): decision topologies coincide up to a homeomorphism `h : X ≃ₜ X`. -/
def RDTEquiv {X L : Type*} [TopologicalSpace X] (D₁ D₂ : X → L) : Prop :=
  ∃ h : X ≃ₜ X, ∀ x : X, D₂ (h x) = D₁ x

theorem decisionEquiv_iff_eq {X L : Type*} (D₁ D₂ : X → L) :
    DecisionEquiv D₁ D₂ ↔ D₁ = D₂ := by
  constructor
  · intro h
    funext x
    have hx : x ∈ DecisionCell D₂ (D₁ x) := by
      rw [← h (D₁ x)]
      rfl
    exact hx.symm
  · rintro rfl _
    rfl

theorem rdtEquiv_refl {X L : Type*} [TopologicalSpace X] (D : X → L) : RDTEquiv D D :=
  ⟨Homeomorph.refl X, fun _ => rfl⟩

/-- **Inclusion 5 (`Decision ⊆ RDT`):** Identical decision partitions trivially induce identical RDT. -/
theorem decisionEquiv_implies_rdtEquiv {X L : Type*} [TopologicalSpace X] {D₁ D₂ : X → L}
    (hD : DecisionEquiv D₁ D₂) : RDTEquiv D₁ D₂ := by
  rw [(decisionEquiv_iff_eq D₁ D₂).mp hD]
  exact rdtEquiv_refl D₂

/-- A contractive behavioral basin around fixed-point motif `x₀` of radius `r > 0` and contraction
rate `0 ≤ ρ < 1` on a metric / pseudometric space `(X, dist)`. -/
structure IsContractiveBasin {X : Type*} [PseudoMetricSpace X] (F : X → X) (x₀ : X) (r ρ : ℝ) :
    Prop where
  fix : F x₀ = x₀
  r_pos : 0 < r
  rho_nonneg : 0 ≤ ρ
  rho_lt_one : ρ < 1
  contr : ∀ x : X, dist x x₀ ≤ r → dist (F x) x₀ ≤ ρ * dist x x₀

/-- **Basin Self-Invariance:**
every trajectory initialized inside the closed basin ball `dist x x₀ ≤ r` remains inside it for
all future steps `t : ℕ`! -/
theorem basin_self_invariant {X : Type*} [PseudoMetricSpace X] {F : X → X} {x₀ : X} {r ρ : ℝ}
    (hb : IsContractiveBasin F x₀ r ρ) {x : X} (hx : dist x x₀ ≤ r) (t : ℕ) :
    dist (F^[t] x) x₀ ≤ r := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := hb.contr (F^[t] x) ih
    have h2 : ρ * dist (F^[t] x) x₀ ≤ 1 * dist (F^[t] x) x₀ :=
      mul_le_mul_of_nonneg_right hb.rho_lt_one.le dist_nonneg
    linarith

/-- **Exact Exponential Basin Snap-Back Law:**
for EVERY initial perturbation `x` within basin radius `r` and EVERY step `t : ℕ`,
`dist (F^[t] x) x₀ ≤ ρ ^ t * dist x x₀`! -/
theorem exponential_basin_snapback {X : Type*} [PseudoMetricSpace X] {F : X → X} {x₀ : X}
    {r ρ : ℝ} (hb : IsContractiveBasin F x₀ r ρ) {x : X} (hx : dist x x₀ ≤ r) (t : ℕ) :
    dist (F^[t] x) x₀ ≤ ρ ^ t * dist x x₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hstay := basin_self_invariant hb hx t
    have hstep := hb.contr (F^[t] x) hstay
    have hmul := mul_le_mul_of_nonneg_left ih hb.rho_nonneg
    linarith

/-- **Asymptotic Basin Snap-Back Convergence (`F^[t] x → x₀`):** -/
theorem basin_tendsto_attractor {X : Type*} [PseudoMetricSpace X] {F : X → X} {x₀ : X} {r ρ : ℝ}
    (hb : IsContractiveBasin F x₀ r ρ) {x : X} (hx : dist x x₀ ≤ r) :
    Filter.Tendsto (fun t : ℕ => F^[t] x) Filter.atTop (nhds x₀) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (exponential_basin_snapback hb hx) ?_
  have hpow : Filter.Tendsto (fun t : ℕ => ρ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb.rho_nonneg hb.rho_lt_one
  simpa using hpow.mul_const (dist x x₀)

/-- **Uniqueness of the Attractor Fixed Point Inside Its Basin:** -/
theorem basin_unique_fixed_point {X : Type*} [MetricSpace X] {F : X → X} {x₀ : X} {r ρ : ℝ}
    (hb : IsContractiveBasin F x₀ r ρ) {y : X} (hy : dist y x₀ ≤ r) (hfix : F y = y) :
    y = x₀ := by
  have hstep := hb.contr y hy
  rw [hfix] at hstep
  have hle : (1 - ρ) * dist y x₀ ≤ 0 := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hb.rho_lt_one
  have hd0 : dist y x₀ ≤ 0 := nonpos_of_mul_nonpos_right hle h1ρ
  exact dist_le_zero.mp hd0

/-- **Two-Basin Separatrix Crossing Permanently Flips the Asymptotic Attractor:**
if `F` has two contractive basins around distinct attractors `x₀ ≠ x₁`, then any state `x` inside
basin 0 snaps back to `x₀` while any state `x'` pushed across the separatrix into basin 1 snaps
to `x₁` — and there exists a finite horizon `T` after which `dist (F^[t] x) (F^[t] x') ≥ dist x₀ x₁ / 2 > 0`
for ALL `t ≥ T`! -/
theorem two_basin_separatrix_flip {X : Type*} [MetricSpace X] {F : X → X}
    {x₀ x₁ : X} {r₀ r₁ ρ₀ ρ₁ : ℝ} (hne : x₀ ≠ x₁)
    (hb₀ : IsContractiveBasin F x₀ r₀ ρ₀) (hb₁ : IsContractiveBasin F x₁ r₁ ρ₁)
    {x x' : X} (hx : dist x x₀ ≤ r₀) (hx' : dist x' x₁ ≤ r₁) :
    Filter.Tendsto (fun t : ℕ => F^[t] x) Filter.atTop (nhds x₀) ∧
      Filter.Tendsto (fun t : ℕ => F^[t] x') Filter.atTop (nhds x₁) ∧
      ∃ T : ℕ, ∀ t ≥ T, dist x₀ x₁ / 2 ≤ dist (F^[t] x) (F^[t] x') := by
  have ht₀ := basin_tendsto_attractor hb₀ hx
  have ht₁ := basin_tendsto_attractor hb₁ hx'
  refine ⟨ht₀, ht₁, ?_⟩
  have hd_pos : 0 < dist x₀ x₁ := dist_pos.mpr hne
  have hε : 0 < dist x₀ x₁ / 4 := by linarith
  have h0_ev := (Metric.tendsto_atTop.mp ht₀) (dist x₀ x₁ / 4) hε
  have h1_ev := (Metric.tendsto_atTop.mp ht₁) (dist x₀ x₁ / 4) hε
  obtain ⟨T₀, hT₀⟩ := h0_ev
  obtain ⟨T₁, hT₁⟩ := h1_ev
  refine ⟨max T₀ T₁, fun t ht => ?_⟩
  have h0t : dist (F^[t] x) x₀ < dist x₀ x₁ / 4 := hT₀ t (le_trans (le_max_left _ _) ht)
  have h1t : dist (F^[t] x') x₁ < dist x₀ x₁ / 4 := hT₁ t (le_trans (le_max_right _ _) ht)
  have htri1 : dist x₀ x₁ ≤ dist x₀ (F^[t] x) + dist (F^[t] x) x₁ := dist_triangle _ _ _
  have htri2 : dist (F^[t] x) x₁ ≤ dist (F^[t] x) (F^[t] x') + dist (F^[t] x') x₁ :=
    dist_triangle _ _ _
  rw [dist_comm x₀ (F^[t] x)] at htri1
  linarith

end

end Relic.Foundations.SelfRefBasinAndRDTCore
