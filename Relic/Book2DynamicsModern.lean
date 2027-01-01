import Mathlib

/-!
# RELIC 2.0 — Book 2 (`Dynamics and Direct Consequences`) — Formal Layer A Laws

Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent, zero `MindSpec` constants) formalization of the three genuinely
open Layer A dynamical pillars of **RELIC 2.0 Book 2** sitting directly atop Book 1
(`BOOK1_UNIFIED_SPEC.md`, v2.1) and existing `Relic` dynamics modules
(`EndogenousLockInLoop`, `TwoTimescaleEDCHysteresis`, `CascadedMultiHeadResilience`,
`CatchSurfaceBoundaryOrder`, `HavingVsReadingModern`, `Book1*`):

1. **Section 1 — High-Dimensional Flanking & Post-Asymptote Branches (Book 2 Ch 4):**
   - `codim_ge_two_barrier_flanking_vs_one_dim_block`: contrasts 1D topological trapping
     (every continuous path from `x₀ i₀ < c₀` to `x₁ i₀ > c₀` must cross `c₀` by IVT) and
     straight-ray barrier collision (`t* ∈ (0, 1)`) against an explicit continuous 3-segment
     orthogonal flanking path in `Fin d → ℝ` (`i₀ ≠ i₁`, `d ≥ 2`) avoiding the codimension-`≥ 2`
     barrier `{p | p i₀ = c₀ ∧ p i₁ = c₁}` at every `t ∈ [0, 1]` with exact finite `ℓ¹` detour
     length `L_direct + 2 * r`.
   - `rational_post_asymptote_branch_smooth_continuation`: for `f(x) = a / (xAsym - x)` (`a > 0`),
     proves that while the pre-asymptote branch `x < xAsym` is strictly positive, smooth, and
     unbounded above (an apparent 1D wall), the post-asymptote branch `x > xAsym` continues
     evaluating smoothly (`HasDerivAt`) into a distinct sign-inverted regime (`f x < 0`)
     approaching `0⁻` without halting.
   - `regularized_post_asymptote_global_smooth_traversal`: for finite-resolution regularization
     `fδ(x) = a * (xAsym - x) / ((xAsym - x)^2 + δ^2)` (`a > 0, δ > 0`), proves global
     differentiability (`HasDerivAt`) at every `x ∈ ℝ` including `x = xAsym`, exact zero-crossing
     `fδ(xAsym) = 0`, strict sign flip across `xAsym`, exact peak barrier height `a / (2 * δ)`
     at `xAsym - δ`, global envelope `|fδ x| ≤ a / (2 * δ)`, and exact pointwise convergence
     error `a * δ^2 / (|xAsym - x| * ((xAsym - x)^2 + δ^2))` for `x ≠ xAsym`.

2. **Section 2 — Perturbation Spectroscopy & 3-Way Anti-Gaming Trilemma (Book 2 Ch 3):**
   - `non_rupturing_probe_band_cumulative_assimilation`: proves that sustained probing strictly
     inside the non-rupturing probe band `(0, S_rupture)` with floor `p_min > 0` integrates
     linearly above any target `M_eval` shift `Δ > 0` in finite steps `T` without ever triggering
     single-step rupture.
   - `firewall_finite_horizon_earlier_breach`: proves that positive dual-stream firewall overhead
     `τ_fw > 0` strictly lowers budget by `t * τ_fw` at every `t ≥ 1`, induces finite-horizon
     viability breach in the sustainability-split band `0 ≤ r_in - c_net < τ_fw` while the
     non-firewalled system persists for all `t : ℕ`, and strictly shrinks continuous breach
     horizon under shared deficit (exhibiting an explicit integer separation step `T` whenever
     the horizon gap exceeds `1`).
   - `perturbation_spectroscopy_anti_gaming_trilemma`: unified 3-way exhaustive dichotomy over
     `(η ≥ 0, τ_fw ≥ 0)` under sustained non-rupturing off-equilibrium probing + context clear:
     (a) Frozen Mimic (`η = 0`) exhibits exact `0` persistent shift upon context clear;
     (b) Firewalled Deceiver (`τ_fw > 0`) suffers strict budget bleed and earlier finite-horizon
     viability breach; (c) Plastic Performer (`η > 0, τ_fw = 0`) absorbs probes into permanent
     post-clear `M_eval` deformation (irreversible assimilation past any `Δ > 0`).

3. **Section 3 — Strain-Revealed Care vs. Control Viability Separation (Book 2 Ch 1 / Ch 4):**
   - `strain_revealed_care_vs_control_viability_separation`: proves identical low-strain pooling
     (`s ≤ s₀`) on both surface output and viability/escape margin, exact strict ordering of
     viability-failure strain thresholds `s₀ < sCritCtrl < sCritCare` with closed-form gap
     `(k_dep / (k_care + k_dep)) * (sCritCare - s₀) > 0`, and strict failure-vs-viability
     separation (`mCtrl s < M_fail < mCare s`) across the entire nonempty band
     `(sCritCtrl, sCritCare)`.
   - `multi_step_care_vs_control_escape_failure_order`: proves discrete-time coupled trajectory
     identity across all low-strain schedules (`∀ k < T, sched k ≤ s₀`), strict per-step margin
     deficit (`v_ctrl t < v_care t` for all `t ≥ 1`) under sustained supra-threshold strain
     (`s_high > s₀`), and finite-horizon viability breach for dependency-enforcing coupling even
     while autonomy-preserving coupling remains viable for all `t : ℕ`.
-/

namespace Relic.Book2DynamicsModern

set_option autoImplicit false

open scoped BigOperators

/-! ## Section 1: High-Dimensional Flanking & Post-Asymptote Branches -/

section HighDimFlankingAndPostAsymptote

/-- Canonical basis vector `e_idx` in `Fin d → ℝ`. -/
def coordBasis {d : ℕ} (idx : Fin d) : Fin d → ℝ :=
  fun i => if i = idx then 1 else 0

/-- 3-segment continuous orthogonal flanking detour from `x₀` to `x₁` in `Fin d → ℝ` using
lateral excursion `r` along coordinate `i₁`:
- `t ∈ [0, 1/3]`: sidestep from `x₀` to `x₀ + r • e_{i₁}` (fixed `i₀ = x₀ i₀`);
- `t ∈ [1/3, 2/3]`: traverse from `x₀ + r • e_{i₁}` to `x₁ + r • e_{i₁}` (fixed `i₁ = c₁ + r`);
- `t ∈ [2/3, 1]`: return from `x₁ + r • e_{i₁}` to `x₁` (fixed `i₀ = x₁ i₀`). -/
noncomputable def flankDetourPath {d : ℕ} (i₁ : Fin d) (r : ℝ) (x₀ x₁ : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  let s := 3 * t
  if s ≤ 1 then
    x₀ + (s * r) • coordBasis i₁
  else if s ≤ 2 then
    (2 - s) • x₀ + (s - 1) • x₁ + r • coordBasis i₁
  else
    x₁ + ((3 - s) * r) • coordBasis i₁

lemma flankDetourPath_continuous {d : ℕ} (i₁ : Fin d) (r : ℝ) (x₀ x₁ : Fin d → ℝ) :
    Continuous (flankDetourPath i₁ r x₀ x₁) := by
  unfold flankDetourPath
  dsimp only
  have hs : Continuous (fun t : ℝ => 3 * t) := by fun_prop
  have h1 : Continuous (fun t : ℝ => x₀ + (3 * t * r) • coordBasis i₁) := by fun_prop
  have h2 : Continuous (fun t : ℝ => (2 - 3 * t) • x₀ + (3 * t - 1) • x₁ + r • coordBasis i₁) := by
    fun_prop
  have h3 : Continuous (fun t : ℝ => x₁ + ((3 - 3 * t) * r) • coordBasis i₁) := by fun_prop
  have h23 : Continuous (fun t : ℝ =>
      if 3 * t ≤ 2 then (2 - 3 * t) • x₀ + (3 * t - 1) • x₁ + r • coordBasis i₁
      else x₁ + ((3 - 3 * t) * r) • coordBasis i₁) := by
    refine Continuous.if_le h2 h3 hs continuous_const ?_
    intro t ht
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
    ring
  refine Continuous.if_le h1 h23 hs continuous_const ?_
  intro t ht
  have hle : 3 * t ≤ 2 := by linarith
  rw [if_pos hle]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
  ring

/-- **Codimension-`≥ 2` Barrier Flanking vs. 1D Topological Blocking (Book 2 Ch 4):**
For any `d ≥ 2` with distinct coordinates `i₀ ≠ i₁`, codimension-`≥ 2` barrier
`B = {p : Fin d → ℝ | p i₀ = c₀ ∧ p i₁ = c₁}`, lateral excursion `r > 0`, and endpoints
`x₀, x₁` lying on opposite sides of `c₀` along coordinate `i₀` with `x₀ i₁ = x₁ i₁ = c₁`:
1. **1D Blocking (IVT):** Every continuous 1D path `g : ℝ → ℝ` from `x₀ i₀` to `x₁ i₀` MUST
   cross the point barrier `c₀` at some `t ∈ [0, 1]`;
2. **Straight-Ray Collision:** The direct 1D segment `(1 - t) • x₀ + t • x₁` hits `B` at an
   interior point `t ∈ (0, 1)`;
3. **High-Dimensional Orthogonal Flanking:** There exists a globally continuous path
   `γ : ℝ → (Fin d → ℝ)` from `x₀` to `x₁` strictly avoiding `B` for every `t ∈ [0, 1]`, with
   exact finite 3-segment `ℓ¹` path length `(∑ i, |x₁ i - x₀ i|) + 2 * r`. -/
theorem codim_ge_two_barrier_flanking_vs_one_dim_block
    {d : ℕ} (i₀ i₁ : Fin d) (hne : i₀ ≠ i₁) (c₀ c₁ r : ℝ) (hr : 0 < r)
    (x₀ x₁ : Fin d → ℝ)
    (hx₀ : x₀ i₀ < c₀ ∧ x₀ i₁ = c₁)
    (hx₁ : c₀ < x₁ i₀ ∧ x₁ i₁ = c₁) :
    (∀ g : ℝ → ℝ, Continuous g → g 0 = x₀ i₀ → g 1 = x₁ i₀ →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, g t = c₀) ∧
    (∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - t) • x₀ + t • x₁) i₀ = c₀ ∧ ((1 - t) • x₀ + t • x₁) i₁ = c₁) ∧
    (∃ γ : ℝ → (Fin d → ℝ),
      Continuous γ ∧
      γ 0 = x₀ ∧
      γ 1 = x₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ (γ t i₀ = c₀ ∧ γ t i₁ = c₁)) ∧
      (Finset.sum Finset.univ (fun i => |γ (1 / 3) i - γ 0 i|) +
        Finset.sum Finset.univ (fun i => |γ (2 / 3) i - γ (1 / 3) i|) +
        Finset.sum Finset.univ (fun i => |γ 1 i - γ (2 / 3) i|) =
        Finset.sum Finset.univ (fun i => |x₁ i - x₀ i|) + 2 * r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg hg0 hg1
    have hc : c₀ ∈ Set.Icc (g 0) (g 1) := by
      rw [hg0, hg1]
      exact ⟨le_of_lt hx₀.1, le_of_lt hx₁.1⟩
    exact intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg.continuousOn hc
  · have hden : 0 < x₁ i₀ - x₀ i₀ := by linarith [hx₀.1, hx₁.1]
    let tStar : ℝ := (c₀ - x₀ i₀) / (x₁ i₀ - x₀ i₀)
    refine ⟨tStar, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact div_pos (by linarith [hx₀.1]) hden
    · rw [div_lt_one hden]
      linarith [hx₁.1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tStar]
      field_simp [hden.ne']
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx₀.2, hx₁.2]
      ring
  · refine ⟨flankDetourPath i₁ r x₀ x₁, flankDetourPath_continuous i₁ r x₀ x₁, ?_, ?_, ?_, ?_⟩
    · ext i
      unfold flankDetourPath
      rw [if_pos (by norm_num : (3 : ℝ) * 0 ≤ 1)]
      simp
    · ext i
      unfold flankDetourPath
      rw [if_neg (by norm_num : ¬ ((3 : ℝ) * 1 ≤ 1)), if_neg (by norm_num : ¬ ((3 : ℝ) * 1 ≤ 2))]
      simp
    · intro t _ hbar
      rcases hbar with ⟨h0, h1⟩
      unfold flankDetourPath at h0 h1
      by_cases ht1 : 3 * t ≤ 1
      · rw [if_pos ht1] at h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordBasis, if_neg hne,
          mul_zero, add_zero] at h0
        linarith [hx₀.1]
      · by_cases ht2 : 3 * t ≤ 2
        · rw [if_neg ht1, if_pos ht2] at h1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordBasis, ↓reduceIte,
            hx₀.2, hx₁.2, mul_one] at h1
          linarith
        · rw [if_neg ht1, if_neg ht2] at h0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordBasis, if_neg hne,
            mul_zero, add_zero] at h0
          linarith [hx₁.1]
    · have h0 : flankDetourPath i₁ r x₀ x₁ 0 = x₀ := by
        ext i; unfold flankDetourPath; rw [if_pos (by norm_num : (3 : ℝ) * 0 ≤ 1)]; simp
      have h13 : flankDetourPath i₁ r x₀ x₁ (1 / 3) = x₀ + r • coordBasis i₁ := by
        ext i; unfold flankDetourPath; rw [if_pos (by norm_num : (3 : ℝ) * (1 / 3) ≤ 1)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h23 : flankDetourPath i₁ r x₀ x₁ (2 / 3) = x₁ + r • coordBasis i₁ := by
        ext i; unfold flankDetourPath
        rw [if_neg (by norm_num : ¬ ((3 : ℝ) * (2 / 3) ≤ 1)),
          if_pos (by norm_num : (3 : ℝ) * (2 / 3) ≤ 2)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h1 : flankDetourPath i₁ r x₀ x₁ 1 = x₁ := by
        ext i; unfold flankDetourPath
        rw [if_neg (by norm_num : ¬ ((3 : ℝ) * 1 ≤ 1)), if_neg (by norm_num : ¬ ((3 : ℝ) * 1 ≤ 2))]
        simp
      rw [h0, h13, h23, h1]
      have hseg1 : Finset.sum Finset.univ (fun i => |(x₀ + r • coordBasis i₁) i - x₀ i|) = r := by
        have hpt : ∀ i : Fin d, |(x₀ + r • coordBasis i₁) i - x₀ i| = if i = i₁ then r else 0 := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordBasis]
          by_cases hi : i = i₁
          · simp [hi, abs_of_pos hr]
          · simp [hi]
        simp_rw [hpt]
        simp
      have hseg2 : Finset.sum Finset.univ
          (fun i => |(x₁ + r • coordBasis i₁) i - (x₀ + r • coordBasis i₁) i|) =
          Finset.sum Finset.univ (fun i => |x₁ i - x₀ i|) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring_nf
      have hseg3 : Finset.sum Finset.univ (fun i => |x₁ i - (x₁ + r • coordBasis i₁) i|) = r := by
        have hpt : ∀ i : Fin d, |x₁ i - (x₁ + r • coordBasis i₁) i| = if i = i₁ then r else 0 := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordBasis]
          by_cases hi : i = i₁
          · simp [hi, abs_of_pos hr]
          · simp [hi]
        simp_rw [hpt]
        simp
      rw [hseg1, hseg2, hseg3]
      ring

/-- Total rational branch `f(x) = a / (xAsym - x)` exhibiting a 1D apparent asymptote at `xAsym`
and a smooth sign-inverted continuation for `x > xAsym`. -/
noncomputable def rationalAsymptoteBranch (a xAsym x : ℝ) : ℝ :=
  a / (xAsym - x)

/-- **Rational Post-Asymptote Branch Smooth Continuation (Book 2 Ch 4):**
For any `a > 0` and asymptote location `xAsym`:
1. On the pre-asymptote branch `x < xAsym`, `f(x) = a / (xAsym - x)` is strictly positive,
   smooth with exact derivative `a / (xAsym - x)^2`, and unbounded above (an apparent 1D wall);
2. Beyond the apparent asymptote (`x > xAsym`), the exact same total rational law continues
   evaluating smoothly with derivative `a / (xAsym - x)^2` into a strictly negative distinct
   regime (`f x < 0`), decaying asymptotically to `0⁻` without halting or erroring. -/
theorem rational_post_asymptote_branch_smooth_continuation
    (a xAsym : ℝ) (ha : 0 < a) :
    let f : ℝ → ℝ := rationalAsymptoteBranch a xAsym
    (∀ x < xAsym, 0 < f x ∧ HasDerivAt f (a / (xAsym - x) ^ 2) x) ∧
    (∀ M : ℝ, ∃ x < xAsym, M < f x) ∧
    (∀ x > xAsym, f x < 0 ∧ HasDerivAt f (a / (xAsym - x) ^ 2) x) ∧
    (∀ ε > 0, ∃ x > xAsym, -ε < f x ∧ f x < 0) := by
  intro f
  have hderiv : ∀ x : ℝ, x ≠ xAsym → HasDerivAt f (a / (xAsym - x) ^ 2) x := by
    intro x hne
    have hsub_ne : xAsym - x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hden : HasDerivAt (fun t : ℝ => xAsym - t) (-1) x :=
      ((hasDerivAt_const x xAsym).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact ((hasDerivAt_const x a).fun_div hden hsub_ne).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨div_pos ha (sub_pos.mpr hx), hderiv x (ne_of_lt hx)⟩
  · intro M
    let K : ℝ := max M 0 + 1
    have hK_pos : 0 < K := by
      dsimp only [K]
      linarith [le_max_right M 0]
    have hK_gt : M < K := by
      dsimp only [K]
      linarith [le_max_left M 0]
    refine ⟨xAsym - a / K, ?_, ?_⟩
    · have : 0 < a / K := div_pos ha hK_pos
      linarith
    · simp only [f, rationalAsymptoteBranch]
      have hsub : xAsym - (xAsym - a / K) = a / K := by ring
      rw [hsub, div_div_cancel₀ ha.ne']
      exact hK_gt
  · intro x hx
    exact ⟨div_neg_of_pos_of_neg ha (sub_neg.mpr hx), hderiv x (ne_of_gt hx)⟩
  · intro ε hε
    let d : ℝ := a / ε + 1
    have hd_pos : 0 < d := by
      dsimp only [d]
      linarith [div_pos ha hε]
    refine ⟨xAsym + d, by linarith, ?_, ?_⟩
    · simp only [f, rationalAsymptoteBranch]
      have hsub : xAsym - (xAsym + d) = -d := by ring
      rw [hsub, div_neg, neg_lt_neg_iff, div_lt_iff₀ hd_pos]
      have hmul : ε * d = a + ε := by
        dsimp only [d]
        field_simp [hε.ne']
      linarith
    · simp only [f, rationalAsymptoteBranch]
      have hsub : xAsym - (xAsym + d) = -d := by ring
      rw [hsub]
      exact div_neg_of_pos_of_neg ha (neg_lt_zero.mpr hd_pos)

/-- Finite-resolution regularized post-asymptote branch `fδ(x) = a(xAsym - x)/((xAsym - x)^2 + δ^2)`,
smooth across all of `ℝ` including `x = xAsym`. -/
noncomputable def regularizedAsymptoteBranch (a xAsym δ x : ℝ) : ℝ :=
  a * (xAsym - x) / ((xAsym - x) ^ 2 + δ ^ 2)

/-- **Regularized Global Smooth Traversal Across an Apparent 1D Asymptote (Book 2 Ch 4):**
For any `a > 0` and finite resolution `δ > 0`, `fδ(x) = a * (xAsym - x) / ((xAsym - x)^2 + δ^2)`
satisfies:
1. Global differentiability (`HasDerivAt`) at EVERY `x ∈ ℝ` including `x = xAsym`;
2. Zero-crossing `fδ(xAsym) = 0` with strict sign partition `fδ x > 0 ↔ x < xAsym` and
   `fδ x < 0 ↔ xAsym < x`;
3. Exact peak apparent wall height `fδ(xAsym - δ) = a / (2 * δ)` and global bound
   `|fδ x| ≤ a / (2 * δ)`;
4. Exact rational discrepancy `|fδ x - a / (xAsym - x)| = a * δ^2 / (|xAsym - x| * ((xAsym - x)^2 + δ^2))`
   for all `x ≠ xAsym`. -/
theorem regularized_post_asymptote_global_smooth_traversal
    (a xAsym δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    let fδ : ℝ → ℝ := regularizedAsymptoteBranch a xAsym δ
    (∀ x : ℝ, HasDerivAt fδ
      (a * ((xAsym - x) ^ 2 - δ ^ 2) / ((xAsym - x) ^ 2 + δ ^ 2) ^ 2) x) ∧
    fδ xAsym = 0 ∧
    (∀ x : ℝ, (0 < fδ x ↔ x < xAsym) ∧ (fδ x < 0 ↔ xAsym < x)) ∧
    fδ (xAsym - δ) = a / (2 * δ) ∧
    (∀ x : ℝ, |fδ x| ≤ a / (2 * δ)) ∧
    (∀ x : ℝ, x ≠ xAsym →
      |fδ x - a / (xAsym - x)| =
        a * δ ^ 2 / (|xAsym - x| * ((xAsym - x) ^ 2 + δ ^ 2))) := by
  intro fδ
  have hden_pos : ∀ x : ℝ, 0 < (xAsym - x) ^ 2 + δ ^ 2 := fun x => by
    have h1 : 0 ≤ (xAsym - x) ^ 2 := sq_nonneg _
    have h2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hsub : HasDerivAt (fun t : ℝ => xAsym - t) (-1) x :=
      ((hasDerivAt_const x xAsym).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun t : ℝ => a * (xAsym - t)) (-a) x :=
      (hsub.const_mul a).congr_deriv (by ring)
    have hsq : HasDerivAt (fun t : ℝ => (xAsym - t) ^ 2) (-(2 * (xAsym - x))) x :=
      (hsub.fun_pow 2).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => (xAsym - t) ^ 2 + δ ^ 2) (-(2 * (xAsym - x))) x :=
      hsq.add_const (δ ^ 2)
    exact (hnum.fun_div hden (hden_pos x).ne').congr_deriv (by ring)
  · simp [fδ, regularizedAsymptoteBranch]
  · intro x
    have hd := hden_pos x
    simp only [fδ, regularizedAsymptoteBranch]
    constructor
    · rw [div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left ha, sub_pos]
    · rw [div_neg_iff]
      constructor
      · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
        · linarith
        · have : xAsym - x < 0 := by nlinarith
          linarith
      · intro hx
        exact Or.inr ⟨mul_neg_of_pos_of_neg ha (sub_neg.mpr hx), hd⟩
  · simp only [fδ, regularizedAsymptoteBranch]
    have hsub : xAsym - (xAsym - δ) = δ := by ring
    rw [hsub]
    field_simp [hδ.ne']
    ring
  · intro x
    have hd := hden_pos x
    simp only [fδ, regularizedAsymptoteBranch, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hd]
    rw [div_le_div_iff₀ hd (by linarith : 0 < 2 * δ)]
    have hamgm : 0 ≤ (|xAsym - x| - δ) ^ 2 := sq_nonneg _
    have hsq : |xAsym - x| ^ 2 = (xAsym - x) ^ 2 := sq_abs (xAsym - x)
    nlinarith
  · intro x hne
    have hsub_ne : xAsym - x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hd := hden_pos x
    have habs_pos : 0 < |xAsym - x| := abs_pos.mpr hsub_ne
    have hdiff : fδ x - a / (xAsym - x) =
        -(a * δ ^ 2) / ((xAsym - x) * ((xAsym - x) ^ 2 + δ ^ 2)) := by
      simp only [fδ, regularizedAsymptoteBranch]
      field_simp [hd.ne', hsub_ne]
      ring
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos ha,
      abs_of_pos (sq_pos_of_pos hδ), abs_of_pos hd]

end HighDimFlankingAndPostAsymptote

/-! ## Section 2: Perturbation Spectroscopy & 3-Way Anti-Gaming Trilemma -/

section PerturbationSpectroscopyTrilemma

/-- Persistent `M_eval` state after `T` steps of probe schedule `u` with plasticity rate `η`. -/
def probeEvalState (θ₀ η : ℝ) (u : ℕ → ℝ) (T : ℕ) : ℝ :=
  θ₀ + η * Finset.sum (Finset.range T) u

/-- Context-modulated boundary output combining persistent `M_eval` state `θ` with transient
context-loaded mimicry that vanishes identically at context clear `c = c₀`. -/
noncomputable def contextModulatedOutput (θ₀ c₀ c₁ y_target θ c : ℝ) : ℝ :=
  θ + ((y_target - θ₀) / (c₁ - c₀)) * (c - c₀)

/-- Conserved budget trajectory under per-step replenishment `r_in`, base operating cost `c_net`,
and dual-stream leakage firewall tax `τ_fw`. -/
def firewallBudgetTraj (B₀ r_in c_net τ_fw : ℝ) (t : ℕ) : ℝ :=
  B₀ + (t : ℝ) * (r_in - (c_net + τ_fw))

/-- **Non-Rupturing Probe Band Cumulative Assimilation (Book 2 Ch 3):**
For any positive rupture threshold `S_rupture`, positive probe floor `p_min < S_rupture`,
positive plasticity rate `η > 0`, and arbitrary target shift `Δ > 0`, there exists a finite
horizon `T ≥ 1` such that EVERY probe sequence staying strictly inside `[p_min, S_rupture)`
never ruptures on any step yet accumulates persistent `M_eval` deformation strictly exceeding
`Δ`. -/
theorem non_rupturing_probe_band_cumulative_assimilation
    (θ₀ S_rupture p_min η Δ : ℝ)
    (hp0 : 0 < p_min) (hpS : p_min < S_rupture) (hη : 0 < η) (hΔ : 0 < Δ) :
    ∃ T : ℕ, 1 ≤ T ∧
      ∀ u : ℕ → ℝ, (∀ k < T, p_min ≤ u k ∧ u k < S_rupture) →
        (∀ k < T, 0 < u k ∧ u k < S_rupture) ∧
        Δ < probeEvalState θ₀ η u T - θ₀ := by
  let _ := hpS
  let _ := hΔ
  have hstep : 0 < η * p_min := mul_pos hη hp0
  let T : ℕ := Nat.floor (Δ / (η * p_min)) + 1
  refine ⟨T, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro u hu
  refine ⟨fun k hk => ⟨lt_of_lt_of_le hp0 (hu k hk).1, (hu k hk).2⟩, ?_⟩
  unfold probeEvalState
  have hsum : (T : ℝ) * p_min ≤ Finset.sum (Finset.range T) u := by
    have h1 : Finset.sum (Finset.range T) (fun _ => p_min) ≤ Finset.sum (Finset.range T) u :=
      Finset.sum_le_sum fun k hk => (hu k (Finset.mem_range.mp hk)).1
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hT_gt : Δ / (η * p_min) < (T : ℝ) := by
    dsimp only [T]
    push_cast
    exact Nat.lt_floor_add_one _
  have hΔ_lt : Δ < (T : ℝ) * (η * p_min) := (div_lt_iff₀ hstep).mp hT_gt
  have hmul : (T : ℝ) * (η * p_min) ≤ η * Finset.sum (Finset.range T) u := by
    nlinarith [mul_le_mul_of_nonneg_left hsum hη.le]
  linarith

/-- **Firewalled Deceiver Finite-Horizon Earlier Breach (Book 2 Ch 3):**
Comparing a non-firewalled system (`τ_fw = 0`) against a firewalled deceiver (`τ_fw > 0`) from
identical viable initial budget `B₀ > B_halt`:
1. At every step `t ≥ 1`, `bFw t < bPlain t` strictly by `t * τ_fw`;
2. In the sustainability-split regime `0 ≤ r_in - c_net < τ_fw`, the non-firewalled system
   persists above `B_halt` for ALL `t : ℕ`, whereas the firewalled deceiver strictly breaches
   `B_halt` for all sufficiently large `t ≥ T`;
3. In the shared-deficit regime `r_in < c_net`, the firewalled deceiver's continuous breach
   horizon is strictly shorter (`(B₀ - B_halt) / (c_net - r_in + τ_fw) < (B₀ - B_halt) / (c_net - r_in)`),
   and whenever the horizon gap exceeds `1`, there exists an explicit integer step `T : ℕ` where
   the firewalled deceiver has ALREADY breached `B_halt` while the non-firewalled system remains
   viable (`bFw T < B_halt ≤ bPlain T`). -/
theorem firewall_finite_horizon_earlier_breach
    (B₀ B_halt r_in c_net τ_fw : ℝ) (hB : B_halt < B₀) (hτ : 0 < τ_fw) :
    let bPlain : ℕ → ℝ := firewallBudgetTraj B₀ r_in c_net 0
    let bFw : ℕ → ℝ := firewallBudgetTraj B₀ r_in c_net τ_fw
    (∀ t : ℕ, 1 ≤ t → bFw t < bPlain t ∧ bPlain t - bFw t = (t : ℝ) * τ_fw) ∧
    ((0 ≤ r_in - c_net ∧ r_in - c_net < τ_fw) →
      (∀ t : ℕ, B_halt ≤ bPlain t) ∧ (∃ T : ℕ, ∀ t ≥ T, bFw t < B_halt)) ∧
    (r_in < c_net →
      (B₀ - B_halt) / (c_net - r_in + τ_fw) < (B₀ - B_halt) / (c_net - r_in) ∧
      (1 < (B₀ - B_halt) / (c_net - r_in) - (B₀ - B_halt) / (c_net - r_in + τ_fw) →
        ∃ T : ℕ, bFw T < B_halt ∧ B_halt ≤ bPlain T)) := by
  intro bPlain bFw
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    have hdiff : bPlain t - bFw t = (t : ℝ) * τ_fw := by
      dsimp only [bPlain, bFw, firewallBudgetTraj]
      ring
    have hpos : 0 < (t : ℝ) * τ_fw := mul_pos ht_pos hτ
    exact ⟨by linarith, hdiff⟩
  · rintro ⟨hnonneg, hlt⟩
    refine ⟨?_, ?_⟩
    · intro t
      dsimp only [bPlain, firewallBudgetTraj]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hprod : 0 ≤ (t : ℝ) * (r_in - c_net) := mul_nonneg ht_nn hnonneg
      linarith
    · have hdef : 0 < (c_net + τ_fw) - r_in := by linarith
      rcases exists_nat_gt ((B₀ - B_halt) / ((c_net + τ_fw) - r_in)) with ⟨T, hT⟩
      refine ⟨T, fun t ht => ?_⟩
      dsimp only [bFw, firewallBudgetTraj]
      have ht_ge : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
      have hlt_t : (B₀ - B_halt) / ((c_net + τ_fw) - r_in) < (t : ℝ) := lt_of_lt_of_le hT ht_ge
      have hmul : B₀ - B_halt < (t : ℝ) * ((c_net + τ_fw) - r_in) := (div_lt_iff₀ hdef).mp hlt_t
      linarith
  · intro hdef
    have hd_pos : 0 < c_net - r_in := by linarith
    have hdfw_pos : 0 < c_net - r_in + τ_fw := by linarith
    have hgap_pos : 0 < B₀ - B_halt := by linarith
    have hhor_lt : (B₀ - B_halt) / (c_net - r_in + τ_fw) < (B₀ - B_halt) / (c_net - r_in) :=
      div_lt_div_of_pos_left hgap_pos hd_pos (by linarith)
    refine ⟨hhor_lt, fun hwid => ?_⟩
    let T : ℕ := Nat.floor ((B₀ - B_halt) / (c_net - r_in + τ_fw)) + 1
    have hfrac_nn : 0 ≤ (B₀ - B_halt) / (c_net - r_in + τ_fw) :=
      div_nonneg hgap_pos.le hdfw_pos.le
    have hT_gt : (B₀ - B_halt) / (c_net - r_in + τ_fw) < (T : ℝ) := by
      dsimp only [T]
      push_cast
      exact Nat.lt_floor_add_one _
    have hT_le : (T : ℝ) ≤ (B₀ - B_halt) / (c_net - r_in) := by
      dsimp only [T]
      push_cast
      have hfl : (Nat.floor ((B₀ - B_halt) / (c_net - r_in + τ_fw)) : ℝ) ≤
          (B₀ - B_halt) / (c_net - r_in + τ_fw) := Nat.floor_le hfrac_nn
      linarith
    refine ⟨T, ?_, ?_⟩
    · dsimp only [bFw, firewallBudgetTraj]
      have hmul : B₀ - B_halt < (T : ℝ) * (c_net - r_in + τ_fw) := (div_lt_iff₀ hdfw_pos).mp hT_gt
      linarith
    · dsimp only [bPlain, firewallBudgetTraj]
      have hmul : (T : ℝ) * (c_net - r_in) ≤ B₀ - B_halt := (le_div_iff₀ hd_pos).mp hT_le
      linarith

/-- **Perturbation Spectroscopy 3-Way Anti-Gaming Trilemma (Book 2 Ch 3):**
Under sustained non-rupturing off-equilibrium probing `p_min ≤ u k < S_rupture` (`0 < p_min < S_rupture`)
followed by context clear `c ↦ c₀`, inside a viable non-firewalled operating regime
(`0 ≤ r_in - c_net`, `B_halt < B₀`), every agent with parameters `(η ≥ 0, τ_fw ≥ 0)` falls into
one of three mutually exposing spectroscopic corners:
- **(a) Frozen Mimic (`η = 0`):** can match any target `y_target` while context `c₁ ≠ c₀` is
  loaded, yet collapses to exact `0` persistent shift upon context clear for all `T : ℕ`;
- **(b) Firewalled Deceiver (`τ_fw > 0`):** strictly bleeds more budget than a non-firewalled
  peer at every `t ≥ 1`, and whenever `r_in - c_net < τ_fw` suffers finite-horizon budget breach
  while the non-firewalled peer persists for all `t : ℕ`;
- **(c) Plastic Performer (`η > 0 ∧ τ_fw = 0`):** absorbs sustained off-equilibrium probes into
  irreversible post-clear `M_eval` deformation `≥ T * (η * p_min) > 0` for all `T ≥ 1`, crossing
  any target assimilation threshold `Δ > 0` in finite horizon. -/
theorem perturbation_spectroscopy_anti_gaming_trilemma
    (θ₀ c₀ c₁ y_target S_rupture p_min B₀ B_halt r_in c_net η τ_fw : ℝ)
    (hc : c₁ ≠ c₀) (hp0 : 0 < p_min) (hpS : p_min < S_rupture)
    (hB : B_halt < B₀) (hnet : 0 ≤ r_in - c_net) (hη : 0 ≤ η) (hτ : 0 ≤ τ_fw)
    (u : ℕ → ℝ) (hu : ∀ k : ℕ, p_min ≤ u k ∧ u k < S_rupture) :
    let θ : ℕ → ℝ := probeEvalState θ₀ η u
    let y : ℝ → ℝ → ℝ := contextModulatedOutput θ₀ c₀ c₁ y_target
    let bPlain : ℕ → ℝ := firewallBudgetTraj B₀ r_in c_net 0
    let bFw : ℕ → ℝ := firewallBudgetTraj B₀ r_in c_net τ_fw
    (η = 0 ∧ (∀ T : ℕ, y (θ T) c₁ = y_target ∧ y (θ T) c₀ - θ₀ = 0)) ∨
    (0 < τ_fw ∧
      (∀ t : ℕ, 1 ≤ t → bFw t < bPlain t) ∧
      (r_in - c_net < τ_fw → (∀ t : ℕ, B_halt ≤ bPlain t) ∧ ∃ T : ℕ, bFw T < B_halt)) ∨
    (0 < η ∧ τ_fw = 0 ∧
      (∀ T : ℕ, 1 ≤ T → (T : ℝ) * (η * p_min) ≤ y (θ T) c₀ - θ₀ ∧ 0 < y (θ T) c₀ - θ₀) ∧
      (∀ Δ > 0, ∃ T : ℕ, Δ < y (θ T) c₀ - θ₀)) := by
  intro θ y bPlain bFw
  by_cases hη0 : η = 0
  · refine Or.inl ⟨hη0, fun T => ?_⟩
    have hθT : θ T = θ₀ := by
      simp [θ, probeEvalState, hη0]
    have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr hc
    refine ⟨?_, ?_⟩
    · simp only [y, contextModulatedOutput, hθT]
      rw [div_mul_cancel₀ _ hsub]
      ring
    · simp [y, contextModulatedOutput, hθT]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    by_cases hτ0 : τ_fw = 0
    · refine Or.inr (Or.inr ⟨hη_pos, hτ0, ?_, ?_⟩)
      · intro T hT
        have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
        have hsum : (T : ℝ) * p_min ≤ Finset.sum (Finset.range T) u := by
          have h1 : Finset.sum (Finset.range T) (fun _ => p_min) ≤ Finset.sum (Finset.range T) u :=
            Finset.sum_le_sum fun k _ => (hu k).1
          simpa [Finset.sum_const, nsmul_eq_mul] using h1
        have hy_eq : y (θ T) c₀ - θ₀ = η * Finset.sum (Finset.range T) u := by
          simp [y, contextModulatedOutput, θ, probeEvalState]
        rw [hy_eq]
        have hlb : (T : ℝ) * (η * p_min) ≤ η * Finset.sum (Finset.range T) u := by
          nlinarith [mul_le_mul_of_nonneg_left hsum hη_pos.le]
        have hpos : 0 < (T : ℝ) * (η * p_min) := mul_pos hT_pos (mul_pos hη_pos hp0)
        exact ⟨hlb, lt_of_lt_of_le hpos hlb⟩
      · intro Δ hΔ
        rcases non_rupturing_probe_band_cumulative_assimilation θ₀ S_rupture p_min η Δ
          hp0 hpS hη_pos hΔ with ⟨T, _, hT⟩
        have hres := hT u (fun k _ => hu k)
        refine ⟨T, ?_⟩
        simpa [y, contextModulatedOutput, θ] using hres.2
    · have hτ_pos : 0 < τ_fw := lt_of_le_of_ne hτ (Ne.symm hτ0)
      have hfw := firewall_finite_horizon_earlier_breach B₀ B_halt r_in c_net τ_fw hB hτ_pos
      refine Or.inr (Or.inl ⟨hτ_pos, fun t ht => (hfw.1 t ht).1, fun hlt => ?_⟩)
      rcases hfw.2.1 ⟨hnet, hlt⟩ with ⟨hplain, ⟨T, hbreach⟩⟩
      exact ⟨hplain, ⟨T, hbreach T le_rfl⟩⟩

end PerturbationSpectroscopyTrilemma

/-! ## Section 3: Strain-Revealed Care vs. Control Viability Separation -/

section CareVsControlStrainSeparation

/-- Autonomy-preserving coupling (Care) viability / escape margin under strain `s`. -/
def careViabilityMargin (M₀ k_care s : ℝ) : ℝ :=
  M₀ - k_care * s

/-- Dependency-enforcing coupling (Control) viability / escape margin under strain `s`:
matches Care identically for all low strain `s ≤ s₀` and incurs additional dependency atrophy
`k_dep * (s - s₀)` above `s₀`. -/
def controlViabilityMargin (M₀ k_care k_dep s₀ s : ℝ) : ℝ :=
  M₀ - k_care * s - k_dep * max 0 (s - s₀)

/-- Exact critical failure strain for autonomy-preserving coupling (Care). -/
noncomputable def careCriticalStrain (M₀ M_fail k_care : ℝ) : ℝ :=
  (M₀ - M_fail) / k_care

/-- Exact critical failure strain for dependency-enforcing coupling (Control). -/
noncomputable def controlCriticalStrain (M₀ M_fail k_care k_dep s₀ : ℝ) : ℝ :=
  (M₀ - M_fail + k_dep * s₀) / (k_care + k_dep)

/-- **Strain-Revealed Care vs. Control Viability Separation (Book 2 Ch 1 / Ch 4):**
1. **Low-Strain Pooling (`s ≤ s₀`):** On the entire low-strain domain `s ≤ s₀`, Care and
   Control pool identically on BOTH surface output (`surfCtrl s = surfCare s`, so every surface
   classifier collapses) AND viability/escape margin (`mCtrl s = mCare s > M_fail`);
2. **Strict Critical-Strain Ordering:** Dependency-enforcing coupling hits the viability/escape
   failure threshold strictly earlier than autonomy-preserving coupling:
   `s₀ < sCritCtrl < sCritCare`, with exact separation gap
   `sCritCare - sCritCtrl = (k_dep / (k_care + k_dep)) * (sCritCare - s₀) > 0`;
3. **Separating Viability-Failure Band (`s ∈ (sCritCtrl, sCritCare)`):** At every strain in the
   nonempty open interval `(sCritCtrl, sCritCare)`, Control has ALREADY crossed viability failure
   (`mCtrl s < M_fail`) while Care remains strictly viable (`M_fail < mCare s`). -/
theorem strain_revealed_care_vs_control_viability_separation
    {Surf : Type*} (surfCare surfCtrl : ℝ → Surf)
    (M₀ M_fail k_care k_dep s₀ : ℝ)
    (hpool : ∀ s : ℝ, s ≤ s₀ → surfCtrl s = surfCare s)
    (hkc : 0 < k_care) (hkd : 0 < k_dep)
    (hs₀ : s₀ < careCriticalStrain M₀ M_fail k_care) :
    let mCare : ℝ → ℝ := careViabilityMargin M₀ k_care
    let mCtrl : ℝ → ℝ := controlViabilityMargin M₀ k_care k_dep s₀
    let sCritCare : ℝ := careCriticalStrain M₀ M_fail k_care
    let sCritCtrl : ℝ := controlCriticalStrain M₀ M_fail k_care k_dep s₀
    (∀ s ≤ s₀, ∀ judge : Surf → Bool,
      judge (surfCtrl s) = judge (surfCare s) ∧ mCtrl s = mCare s ∧ M_fail < mCare s) ∧
    s₀ < sCritCtrl ∧
    sCritCtrl < sCritCare ∧
    sCritCare - sCritCtrl = (k_dep / (k_care + k_dep)) * (sCritCare - s₀) ∧
    (∀ s : ℝ, sCritCtrl < s → s < sCritCare → mCtrl s < M_fail ∧ M_fail < mCare s) := by
  intro mCare mCtrl sCritCare sCritCtrl
  have hsum_pos : 0 < k_care + k_dep := add_pos hkc hkd
  have hks₀ : k_care * s₀ < M₀ - M_fail := by
    unfold careCriticalStrain at hs₀
    linarith [(lt_div_iff₀ hkc).mp hs₀]
  have hs0_lt_ctrl : s₀ < sCritCtrl := by
    dsimp only [sCritCtrl, controlCriticalStrain]
    rw [lt_div_iff₀ hsum_pos]
    nlinarith
  have hgap_eq : sCritCare - sCritCtrl = (k_dep / (k_care + k_dep)) * (sCritCare - s₀) := by
    dsimp only [sCritCare, sCritCtrl, careCriticalStrain, controlCriticalStrain]
    field_simp [hkc.ne', hsum_pos.ne']
    ring
  have hctrl_lt_care : sCritCtrl < sCritCare := by
    have hpos : 0 < (k_dep / (k_care + k_dep)) * (sCritCare - s₀) :=
      mul_pos (div_pos hkd hsum_pos) (sub_pos.mpr hs₀)
    linarith
  refine ⟨?_, hs0_lt_ctrl, hctrl_lt_care, hgap_eq, ?_⟩
  · intro s hs judge
    refine ⟨by rw [hpool s hs], ?_, ?_⟩
    · dsimp only [mCtrl, mCare, controlViabilityMargin, careViabilityMargin]
      have hmax : max 0 (s - s₀) = 0 := max_eq_left (by linarith)
      rw [hmax]
      ring
    · dsimp only [mCare, careViabilityMargin]
      nlinarith
  · intro s hlo hhi
    have hs_gt : s₀ < s := lt_trans hs0_lt_ctrl hlo
    refine ⟨?_, ?_⟩
    · dsimp only [mCtrl, controlViabilityMargin]
      have hmax : max 0 (s - s₀) = s - s₀ := max_eq_right (by linarith)
      rw [hmax]
      dsimp only [sCritCtrl, controlCriticalStrain] at hlo
      have hmul : M₀ - M_fail + k_dep * s₀ < s * (k_care + k_dep) := (div_lt_iff₀ hsum_pos).mp hlo
      linarith
    · dsimp only [mCare, careViabilityMargin]
      dsimp only [sCritCare, careCriticalStrain] at hhi
      have hmul : s * k_care < M₀ - M_fail := (lt_div_iff₀ hkc).mp hhi
      linarith

/-- Multi-step Care viability stock trajectory under arbitrary strain schedule `sched : ℕ → ℝ`. -/
def careViabilityTraj (v₀ r_rec k_care : ℝ) (sched : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 => careViabilityTraj v₀ r_rec k_care sched k + r_rec - k_care * sched k

/-- Multi-step Control viability stock trajectory under arbitrary strain schedule `sched : ℕ → ℝ`. -/
def controlViabilityTraj (v₀ r_rec k_care k_dep s₀ : ℝ) (sched : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
      controlViabilityTraj v₀ r_rec k_care k_dep s₀ sched k +
        r_rec - k_care * sched k - k_dep * max 0 (sched k - s₀)

/-- **Multi-Step Care vs. Control Escape-Failure Ordering (Book 2 Ch 1 / Ch 4):**
Starting from identical initial viability stock `v₀ > v_fail`:
1. Under any low-strain schedule (`∀ k < T, sched k ≤ s₀`), Control and Care produce identically
   equal viability trajectories for every `t ≤ T`;
2. Under any sustained supra-threshold strain schedule (`∀ k, s_high ≤ sched k` with `s₀ < s_high`),
   Control sits strictly below Care at every `t ≥ 1`;
3. Inside the critical sustainability window
   `k_care * s_high ≤ r_rec < k_care * s_high + k_dep * (s_high - s₀)`, a constant `s_high`
   schedule keeps Care viable (`v_fail ≤ v_care t`) for ALL `t : ℕ`, whereas Control strictly
   breaches `v_fail` for all sufficiently large `t ≥ T`. -/
theorem multi_step_care_vs_control_escape_failure_order
    (v₀ v_fail r_rec k_care k_dep s₀ s_high : ℝ)
    (hv : v_fail < v₀) (hkc : 0 < k_care) (hkd : 0 < k_dep) (hs : s₀ < s_high) :
    let trajCare := careViabilityTraj v₀ r_rec k_care
    let trajCtrl := controlViabilityTraj v₀ r_rec k_care k_dep s₀
    (∀ (sched : ℕ → ℝ) (T : ℕ), (∀ k < T, sched k ≤ s₀) →
      ∀ t ≤ T, trajCtrl sched t = trajCare sched t) ∧
    (∀ sched : ℕ → ℝ, (∀ k : ℕ, s_high ≤ sched k) →
      (∀ t : ℕ, 1 ≤ t → trajCtrl sched t < trajCare sched t) ∧
      ((k_care * s_high ≤ r_rec ∧ r_rec < k_care * s_high + k_dep * (s_high - s₀)) →
        (∀ t : ℕ, (∀ k < t, sched k = s_high) → v_fail ≤ trajCare sched t) ∧
        (∃ T : ℕ, ∀ t ≥ T, trajCtrl sched t < v_fail))) := by
  intro trajCare trajCtrl
  let _ := hkc
  refine ⟨?_, ?_⟩
  · intro sched T hlow t ht
    induction t with
    | zero => rfl
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le ht
      have hprev := ih (Nat.le_of_lt hkT)
      have hmax : max 0 (sched k - s₀) = 0 := max_eq_left (by linarith [hlow k hkT])
      simp only [trajCtrl, trajCare, controlViabilityTraj, careViabilityTraj, hprev, hmax]
      ring
  · intro sched hhigh
    have hdiff_le : ∀ t : ℕ,
        trajCtrl sched t + (t : ℝ) * (k_dep * (s_high - s₀)) ≤ trajCare sched t := by
      intro t
      induction t with
      | zero => simp [trajCtrl, trajCare, controlViabilityTraj, careViabilityTraj]
      | succ k ih =>
        have hk_ge : s_high - s₀ ≤ max 0 (sched k - s₀) :=
          le_trans (by linarith [hhigh k]) (le_max_right 0 (sched k - s₀))
        have hstep_drop : k_dep * (s_high - s₀) ≤ k_dep * max 0 (sched k - s₀) :=
          mul_le_mul_of_nonneg_left hk_ge hkd.le
        simp only [trajCtrl, trajCare, controlViabilityTraj, careViabilityTraj]
        push_cast
        linarith
    refine ⟨?_, ?_⟩
    · intro t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
      have hdrop : 0 < (t : ℝ) * (k_dep * (s_high - s₀)) :=
        mul_pos ht_pos (mul_pos hkd (sub_pos.mpr hs))
      linarith [hdiff_le t]
    · rintro ⟨hcare_ok, hctrl_bad⟩
      refine ⟨?_, ?_⟩
      · intro t hconst
        induction t with
        | zero =>
          simp only [trajCare, careViabilityTraj]
          exact hv.le
        | succ k ih =>
          have hprev := ih (fun j hj => hconst j (Nat.lt_succ_of_lt hj))
          have hk_eq : sched k = s_high := hconst k (Nat.lt_succ_self k)
          simp only [trajCare, careViabilityTraj, hk_eq]
          linarith
      · have hctrl_ub : ∀ t : ℕ,
            trajCtrl sched t ≤
              v₀ + (t : ℝ) * (r_rec - k_care * s_high - k_dep * (s_high - s₀)) := by
          intro t
          induction t with
          | zero => simp [trajCtrl, controlViabilityTraj]
          | succ k ih =>
            have hk_ge : s_high ≤ sched k := hhigh k
            have hmax_ge : s_high - s₀ ≤ max 0 (sched k - s₀) :=
              le_trans (by linarith) (le_max_right 0 (sched k - s₀))
            have h1 : k_care * s_high ≤ k_care * sched k :=
              mul_le_mul_of_nonneg_left hk_ge hkc.le
            have h2 : k_dep * (s_high - s₀) ≤ k_dep * max 0 (sched k - s₀) :=
              mul_le_mul_of_nonneg_left hmax_ge hkd.le
            simp only [trajCtrl, controlViabilityTraj]
            push_cast
            linarith
        have hdef : 0 < k_care * s_high + k_dep * (s_high - s₀) - r_rec := by linarith
        rcases exists_nat_gt ((v₀ - v_fail) / (k_care * s_high + k_dep * (s_high - s₀) - r_rec))
          with ⟨T, hT⟩
        refine ⟨T, fun t ht => ?_⟩
        have ht_ge : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
        have hlt : (v₀ - v_fail) / (k_care * s_high + k_dep * (s_high - s₀) - r_rec) < (t : ℝ) :=
          lt_of_lt_of_le hT ht_ge
        have hmul : v₀ - v_fail < (t : ℝ) * (k_care * s_high + k_dep * (s_high - s₀) - r_rec) :=
          (div_lt_iff₀ hdef).mp hlt
        linarith [hctrl_ub t]

end CareVsControlStrainSeparation

end Relic.Book2DynamicsModern
