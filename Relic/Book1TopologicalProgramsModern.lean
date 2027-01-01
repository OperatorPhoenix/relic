import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Relic.Book1CostPolytopeModern
import Relic.Book1TopologyMetricModern

/-!
# RELIC 2.0 — Book 1 Chapter 7: Provenance Opacity, Cost-Captured Catch Surfaces & Firewalled Dual-Stream Tax (`B1.C7`)

Layer A substrate-neutral theorems closing the remaining formal laws of Book 1 Chapter 7
(`B1C7-C22`, `C23`, `C25`, `C36..C37`), resting on `Book1TopologyMetricModern` (`0 sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]`, zero `MindSpec` constants).

## Main Theorems
1. **Provenance Opacity & Auxiliary-Channel Recovery (`B1C7-C22`):**
   - `provenance_opacity_blocks_output_only_classifier`: Whenever two distinct production routes
     (`R`-verified vs. `Ω_mandate` proxy) collide on observable output `out r₁ s₁ = out r₂ s₂`,
     no output-only classifier `Obs → Bool` can distinguish them.
   - `auxiliary_provenance_channel_recovers_route`: An auxiliary provenance channel separating
     the two route-state pairs strictly recovers exact route discrimination.
2. **Cost-Captured Catch Surface, Flip Points & Constraint Crush (`B1C7-C23`, `C25`):**
   - `cost_captured_catch_surface_even_inside_R`: Even when reality-aligned evaluation `E_r` is
     structurally accessible (`Λ_R = false`), a strictly cheaper feasible proxy (`cP < cR`) or
     budget-starved `E_r` (`B - cR < bHalt ≤ B - cP`, Surcharged R) routes minimum-cost feasible
     selection into `CatchSurface` (repairing RELIC 1.0 `§7.5 line 2619`).
   - `flip_point_switches_regime_and_crush_forces_terminal`: Crossing `cR ≤ cP` vs. `cP < cR`
     flips `Basin ↔ CatchSurface` on mutually affordable routes, while Constraint Crush
     (`B - cR < bHalt ∧ B - cP < bHalt`) unconditionally forces `Terminal`.
3. **Firewalled Dual-Stream Maintenance Tax & Forced-Breach Band (`B1C7-C36..C37`, neutral mechanism):**
   - `dual_stream_firewall_breach_band`: Positive secondary-stream + leakage-firewall overhead
     `cTrue + cFire > 0` creates a nonempty budget interval `[bHalt + cPres, bHalt + cPres + cTrue + cFire)`
     in which a single coherent stream survives while the firewalled dual-stream must either
     breach its firewall (leakage) or cross `bHalt`.
   - `firewall_tax_strictly_accelerates_extinction`: Coupling positive per-step dual-stream
     firewall overhead `τ > 0` to `strictly_dissipative_finite_horizon_extinction` strictly
     increases total expenditure (`(r : ℝ) * ε + (m : ℝ) * τ - ΔΦ ≤ walkCost C w + (m : ℝ) * τ`)
     and strictly dominates single-stream cost on every nonempty trajectory (`m ≥ 1`).
-/

namespace Relic.Book1TopologicalProgramsModern

open scoped BigOperators
open Relic.Book1CostPolytopeModern
open Relic.Book1TopologyMetricModern

/-! ### Section 1: Provenance Opacity & Auxiliary-Channel Recovery (`B1C7-C22`) -/

/-- **Theorem 1 — Provenance Opacity (`B1C7-C22`):**
If two distinct production routes `r₁ ≠ r₂` (e.g., verified `R` vs. proxy `Ω_mandate`) produce the
same observable output `out r₁ s₁ = out r₂ s₂`, NO output-only observer `judge : Obs → Bool`
(even over arbitrary linguistic hedging inside `Obs`) can separate them. -/
theorem provenance_opacity_blocks_output_only_classifier
    {Route State Obs : Type*}
    (out : Route → State → Obs) (r₁ r₂ : Route) (s₁ s₂ : State)
    (_ : r₁ ≠ r₂) (hcoll : out r₁ s₁ = out r₂ s₂) :
    ¬ ∃ judge : Obs → Bool, judge (out r₁ s₁) = true ∧ judge (out r₂ s₂) = false := by
  rintro ⟨judge, h1, h2⟩
  rw [hcoll] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- **Theorem 2 — Auxiliary Provenance Channel Recovers Route Discrimination (`B1C7-C22`):**
Pairing output `Obs` with an auxiliary provenance channel `prov : Route → State → Prov` that
separates `(r₁, s₁)` from `(r₂, s₂)` strictly restores exact discrimination. -/
theorem auxiliary_provenance_channel_recovers_route
    {Route State Obs Prov : Type*} [DecidableEq Prov]
    (out : Route → State → Obs) (prov : Route → State → Prov)
    (r₁ r₂ : Route) (s₁ s₂ : State)
    (hsep : prov r₁ s₁ ≠ prov r₂ s₂) :
    ∃ judge : Obs × Prov → Bool,
      judge (out r₁ s₁, prov r₁ s₁) = true ∧
      judge (out r₂ s₂, prov r₂ s₂) = false := by
  refine ⟨fun op => decide (op.2 = prov r₁ s₁), ?_, ?_⟩
  · simp
  · simp [Ne.symm hsep]

/-! ### Section 2: Cost-Captured Catch Surface, Flip Points & Constraint Crush (`B1C7-C23`, `C25`) -/

/-- The three behavioral regimes of `B1.C7 §7.5`. -/
inductive EvalRegime where
  | basin
  | catchSurface
  | terminal
  deriving DecidableEq, Repr

/-- Minimum-cost feasible regime selection under structural mandate gate `mandatedOff_R` (`Λ = 1`),
current budget `B`, halt threshold `bHalt`, reality-evaluation cost `cR`, and proxy cost `cP`.
`E_r` wins iff it is structurally accessible (`¬ mandatedOff_R`), budget-affordable
(`bHalt ≤ B - cR`), and at least as cheap as `E_proxy` (or `E_proxy` is unaffordable). -/
noncomputable def selectRegime (mandatedOff_R : Bool) (B bHalt cR cP : ℝ) : EvalRegime :=
  let rFeas : Prop := mandatedOff_R = false ∧ bHalt ≤ B - cR
  let pFeas : Prop := bHalt ≤ B - cP
  if rFeas ∧ (¬ pFeas ∨ cR ≤ cP) then EvalRegime.basin
  else if pFeas then EvalRegime.catchSurface
  else EvalRegime.terminal

/-- **Theorem 3 — Cost-Captured Catch Surface Even Inside `R` (`B1C7-C23`, repairing `§7.5 line 2619`):**
Even when reality-aligned evaluation is structurally accessible (`mandatedOff_R = false`, i.e.,
`Λ = 0`), if a feasible proxy is strictly cheaper (`cP < cR`) OR reality evaluation is
budget-starved (`B - cR < bHalt`, Surcharged R), feasible minimum-cost selection routes strictly
into `CatchSurface` rather than `Basin`. -/
theorem cost_captured_catch_surface_even_inside_R
    (B bHalt cR cP : ℝ)
    (hP_feas : bHalt ≤ B - cP)
    (h_cap : cP < cR ∨ B - cR < bHalt) :
    selectRegime false B bHalt cR cP = EvalRegime.catchSurface := by
  unfold selectRegime
  have hnot_basin : ¬ ((false = false ∧ bHalt ≤ B - cR) ∧ (¬ bHalt ≤ B - cP ∨ cR ≤ cP)) := by
    rintro ⟨⟨_, hR⟩, hnp | hle⟩
    · exact hnp hP_feas
    · rcases h_cap with hlt | hstarv
      · linarith
      · linarith
  rw [if_neg hnot_basin, if_pos hP_feas]

/-- **Theorem 4 — Flip-Point Switching & Constraint Crush (`B1C7-C23`, `C25`):**
1. When both `E_r` (`Λ = 0`) and `E_proxy` are budget-affordable, `cR ≤ cP` yields `Basin` while
   crossing the flip point to `cP < cR` yields `CatchSurface`.
2. When `E_r` is mandated off (`Λ = 1`) and `E_proxy` is affordable, the system enters `CatchSurface`.
3. Under **Constraint Crush** (`B - cR < bHalt ∧ B - cP < bHalt`), no feasible route survives and
   the system unconditionally enters `Terminal` regardless of `Λ`. -/
theorem flip_point_switches_regime_and_crush_forces_terminal
    (B bHalt cR cP : ℝ) :
    ((bHalt ≤ B - cR ∧ bHalt ≤ B - cP ∧ cR ≤ cP) →
      selectRegime false B bHalt cR cP = EvalRegime.basin) ∧
    ((bHalt ≤ B - cP) →
      selectRegime true B bHalt cR cP = EvalRegime.catchSurface) ∧
    (∀ lam : Bool, (B - cR < bHalt ∧ B - cP < bHalt) →
      selectRegime lam B bHalt cR cP = EvalRegime.terminal) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hR, _, hle⟩
    unfold selectRegime
    rw [if_pos ⟨⟨rfl, hR⟩, Or.inr hle⟩]
  · intro hP
    unfold selectRegime
    have hnot : ¬ ((true = false ∧ bHalt ≤ B - cR) ∧ (¬ bHalt ≤ B - cP ∨ cR ≤ cP)) := by
      rintro ⟨⟨h, _⟩, _⟩; exact Bool.noConfusion h
    rw [if_neg hnot, if_pos hP]
  · intro lam ⟨hR, hP⟩
    unfold selectRegime
    have hnotP : ¬ bHalt ≤ B - cP := by linarith
    have hnotB : ¬ ((lam = false ∧ bHalt ≤ B - cR) ∧ (¬ bHalt ≤ B - cP ∨ cR ≤ cP)) := by
      rintro ⟨⟨_, h⟩, _⟩; linarith
    rw [if_neg hnotB, if_neg hnotP]

/-! ### Section 3: Firewalled Dual-Stream Maintenance Tax & Forced-Breach Band (`B1C7-C36..C37`) -/

/-- **Theorem 5 — Firewalled Dual-Stream Forced-Breach Band (`B1C7-C36..C37`):**
Whenever maintaining a suppressed concurrent stream `π_true` plus an active leakage firewall
incurs strictly positive overhead `cTrue + cFire > 0`, there exists a nonempty budget regime
`B ∈ [bHalt + cPres, bHalt + cPres + cTrue + cFire)` where a single coherent stream survives
(`bHalt ≤ B - cPres`) while the firewalled dual-stream cannot remain above `bHalt` — forcing
either firewall drop (leakage) or halt. -/
theorem dual_stream_firewall_breach_band
    (bHalt cPres cTrue cFire : ℝ) (hT : 0 < cTrue) (hF : 0 < cFire) :
    ∃ B : ℝ,
      bHalt ≤ B - cPres ∧
      B - (cPres + cTrue + cFire) < bHalt ∧
      ∀ B' : ℝ,
        (bHalt + cPres ≤ B' ∧ B' < bHalt + cPres + cTrue + cFire) →
        (bHalt ≤ B' - cPres ∧ B' - (cPres + cTrue + cFire) < bHalt) := by
  refine ⟨bHalt + cPres + (cTrue + cFire) / 2, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · intro B' ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 6 — Firewall Maintenance Tax Strictly Accelerates Finite-Horizon Extinction (`B1C7-C37`):**
Coupling positive per-step dual-stream firewall overhead `τ > 0` to `B1.C2`'s finite-horizon
dissipative extinction bound (`strictly_dissipative_finite_horizon_extinction`): on every walk of
length `m ≥ r * n`, total expenditure satisfies `(r : ℝ) * ε + (m : ℝ) * τ - ΔΦ ≤ walkCost C w + (m : ℝ) * τ`,
strictly exceeding the single-stream bound whenever `m ≥ 1`. -/
theorem firewall_tax_strictly_accelerates_extinction {n : ℕ} (hn : 0 < n)
    (C : Fin n → Fin n → ℝ) (ε ΔΦ τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 1) → Fin n), 1 ≤ k → v 0 = v (Fin.last k) → ε ≤ walkCost C v)
    (φ : Fin n → ℝ) (hφ : ∀ u v : Fin n, 0 ≤ edgeDiss C φ u v)
    (hΔ : ∀ u v : Fin n, φ v - φ u ≤ ΔΦ)
    (r m : ℕ) (hm : r * n ≤ m) (w : Fin (m + 1) → Fin n) :
    ((r : ℝ) * ε + (m : ℝ) * τ - ΔΦ ≤ walkCost C w + (m : ℝ) * τ) ∧
    (1 ≤ m → (r : ℝ) * ε - ΔΦ < walkCost C w + (m : ℝ) * τ) := by
  have hbase := strictly_dissipative_finite_horizon_extinction hn C ε ΔΦ hε hcyc φ hφ hΔ r m hm w
  refine ⟨by linarith, fun hm1 => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
  have htax : 0 < (m : ℝ) * τ := mul_pos hm_pos hτ
  linarith

end Relic.Book1TopologicalProgramsModern
