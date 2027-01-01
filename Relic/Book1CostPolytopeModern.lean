import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RELIC 2.0 — Book 1 §2.6.1 Cost-Potential Polytope `P(C)`, Chirality & `M_eval` Loop Work

Layer A substrate-neutral theorems upgrading RELIC 1.0 §2.6.1 (`B1C2-C30..C33`) from an informal
"canonical split" claim into exact discrete gauge geometry over the feasible potential polytope
`P(C) = { φ | ∀ (u → v), C(u, v) + (φ(u) - φ(v)) ≥ 0 }`, plus the exact history-deforming
(`M_eval ≠ 0`) loop decomposition. Machine-checked (`0 sorry`, standard axioms
`[propext, Classical.choice, Quot.sound]`, zero `MindSpec` constants).

## Main Theorems
1. `walkDiss_eq_walkCost_plus_endpoint_potential` & `optimal_walk_order_invariant_across_polytope`:
   Along any finite walk `v : Fin (k + 1) → α`, total dissipation equals signed walk cost plus
   endpoint potential difference `φ(v 0) - φ(v (last k))`; therefore optimal walk comparisons
   between fixed endpoints are **100% invariant across the entire polytope `P(C)`** (even for
   walks of different lengths `k₁, k₂`).
2. `round_trip_diss_invariant_across_polytope`:
   For any forward walk `s₁ → s₂` and return walk `s₂ → s₁`, total round-trip dissipation equals
   total signed round-trip cost, identically independent of `φ ∈ P(C)`.
3. `reversible_core_zero_cycle_unique_potential`:
   On any zero-sum closed cycle (`∑ c i = 0`), every valid potential `φ ∈ P(C)` forces exact
   zero edge dissipation `D_φ(e_i) = 0` on every cycle edge AND uniquely fixes `φ(next i) - φ(i)`
   across all `φ₁, φ₂ ∈ P(C)` (uniqueness up to additive constant on the reversible core).
4. `two_cycle_dissipation_gauge_ambiguous`:
   Conversely, on ANY strictly dissipative 2-cycle (`c01 + c10 > 0`), one-way dissipation is
   genuinely non-canonical from `C` alone: `P(C)` always simultaneously contains a symmetric
   gauge (`D(0→1) = D(1→0)`), a forward-zero gauge (`D(0→1) = 0 < D(1→0)`), and a reverse-zero
   gauge (`D(1→0) = 0 < D(0→1)`).
5. `three_cycle_chirality_refutes_symmetry`:
   Genuine gauge-invariant directional asymmetry first becomes unavoidable at 3-cycles:
   whenever `C 0 1 + C 1 2 + C 2 0 ≠ C 0 2 + C 2 1 + C 1 0`, NO potential `φ : Fin 3 → ℝ` can
   make `D_φ(u, v) = C u v + (φ u - φ v)` symmetric.
6. `deforming_loop_eq_tangent_plus_meval_work`:
   When `M_eval ≠ 0` moves weights `W_0 → … → W_{m-1}` during a spatial/sensory loop, realized
   loop cost splits identically into the frozen-weight tangent loop at `W_0` plus `M_eval`
   deformation work, which vanishes identically once weights stabilize.
-/

namespace Relic.Book1CostPolytopeModern

open scoped BigOperators

/-- Edge dissipation induced by cost `C` and potential `φ` using §2.6.1 sign convention
(`ΔΦ(u → v) = φ u - φ v`, so descending `φ` recovers budget). -/
def edgeDiss {α : Type*} (C : α → α → ℝ) (φ : α → ℝ) (u v : α) : ℝ :=
  C u v + (φ u - φ v)

/-- Signed walk cost along `v : Fin (k + 1) → α`. -/
def walkCost {α : Type*} {k : ℕ} (C : α → α → ℝ) (v : Fin (k + 1) → α) : ℝ :=
  ∑ i : Fin k, C (v i.castSucc) (v i.succ)

/-- Total walk dissipation along `v : Fin (k + 1) → α` under potential `φ`. -/
def walkDiss {α : Type*} {k : ℕ} (C : α → α → ℝ) (φ : α → ℝ) (v : Fin (k + 1) → α) : ℝ :=
  ∑ i : Fin k, edgeDiss C φ (v i.castSucc) (v i.succ)

/-- Exact finite telescoping helper `∑ (f i - f (i+1)) = f 0 - f (last k)`. -/
lemma fin_telescope_desc : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
    (∑ i : Fin k, (f i.castSucc - f i.succ)) = f 0 - f (Fin.last k)
  | 0, f => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_telescope_desc k (fun j => f j.castSucc)
    have hstep :
        (∑ i : Fin k, (f i.castSucc.castSucc - f i.castSucc.succ)) =
        f 0 - f (Fin.last k).castSucc := by
      simpa using ih
    rw [hstep]
    have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := by
      ext; simp
    rw [hlast_succ]
    ring

/-- **Walk Dissipation Equals Signed Walk Cost Plus Endpoint Potential Difference:**
`walkDiss C φ v = walkCost C v + (φ (v 0) - φ (v (Fin.last k)))`. -/
theorem walkDiss_eq_walkCost_plus_endpoint_potential {α : Type*} {k : ℕ}
    (C : α → α → ℝ) (φ : α → ℝ) (v : Fin (k + 1) → α) :
    walkDiss C φ v = walkCost C v + (φ (v 0) - φ (v (Fin.last k))) := by
  unfold walkDiss walkCost edgeDiss
  rw [Finset.sum_add_distrib]
  rw [fin_telescope_desc k (fun j => φ (v j))]

/-- **Theorem 1 — Optimal Walk Ordering Is 100% Invariant Across the Entire Polytope `P(C)`:**
For any two walks `v₁, v₂` (possibly of different lengths `k₁, k₂`) sharing start and end vertices,
and any two potentials `φ₁, φ₂`, `v₁` beats `v₂` under `D_{φ₁}` iff `v₁` beats `v₂` under `D_{φ₂}`. -/
theorem optimal_walk_order_invariant_across_polytope {α : Type*} {k₁ k₂ : ℕ}
    (C : α → α → ℝ) (φ₁ φ₂ : α → ℝ)
    (v₁ : Fin (k₁ + 1) → α) (v₂ : Fin (k₂ + 1) → α)
    (h0 : v₁ 0 = v₂ 0) (hend : v₁ (Fin.last k₁) = v₂ (Fin.last k₂)) :
    walkDiss C φ₁ v₁ ≤ walkDiss C φ₁ v₂ ↔ walkDiss C φ₂ v₁ ≤ walkDiss C φ₂ v₂ := by
  rw [walkDiss_eq_walkCost_plus_endpoint_potential, walkDiss_eq_walkCost_plus_endpoint_potential,
      walkDiss_eq_walkCost_plus_endpoint_potential, walkDiss_eq_walkCost_plus_endpoint_potential,
      h0, hend]
  constructor <;> intro h <;> linarith

/-- **Theorem 2 — Symmetrized Round-Trip Dissipation Is Invariant Across `P(C)`:**
For any forward walk `s₁ → s₂` and return walk `s₂ → s₁`, total round-trip dissipation equals
total signed round-trip cost, identically independent of `φ`. -/
theorem round_trip_diss_invariant_across_polytope {α : Type*} {k₁ k₂ : ℕ}
    (C : α → α → ℝ) (φ : α → ℝ)
    (v₁ : Fin (k₁ + 1) → α) (v₂ : Fin (k₂ + 1) → α)
    (h12 : v₁ (Fin.last k₁) = v₂ 0) (h21 : v₂ (Fin.last k₂) = v₁ 0) :
    walkDiss C φ v₁ + walkDiss C φ v₂ = walkCost C v₁ + walkCost C v₂ := by
  rw [walkDiss_eq_walkCost_plus_endpoint_potential, walkDiss_eq_walkCost_plus_endpoint_potential,
      h12, h21]
  ring

/-- **Theorem 3 — Reversible Core Uniqueness (`∑ c i = 0`):**
On any zero-sum closed cycle indexed by a bijection `hnext` on `Fin (n + 1)`, every valid
potential `φ₁, φ₂ ∈ P(C)` forces exact zero dissipation on EVERY cycle edge AND uniquely fixes
`φ₁(hnext i) - φ₁(i) = φ₂(hnext i) - φ₂(i)` (uniqueness up to additive constant on the reversible core). -/
theorem reversible_core_zero_cycle_unique_potential {n : ℕ}
    (c φ₁ φ₂ : Fin (n + 1) → ℝ)
    (hnext : Fin (n + 1) → Fin (n + 1)) (hbij : Function.Bijective hnext)
    (hzero : ∑ i : Fin (n + 1), c i = 0)
    (h1 : ∀ i, 0 ≤ c i + (φ₁ i - φ₁ (hnext i)))
    (h2 : ∀ i, 0 ≤ c i + (φ₂ i - φ₂ (hnext i))) :
    ∀ i : Fin (n + 1),
      (c i + (φ₁ i - φ₁ (hnext i)) = 0) ∧
      (φ₁ (hnext i) - φ₁ i = φ₂ (hnext i) - φ₂ i) := by
  have hsum_eq : ∀ φ : Fin (n + 1) → ℝ,
      (∑ i : Fin (n + 1), (c i + (φ i - φ (hnext i)))) = 0 := by
    intro φ
    have hperm : (∑ i : Fin (n + 1), φ (hnext i)) = ∑ i : Fin (n + 1), φ i :=
      Equiv.sum_comp (Equiv.ofBijective hnext hbij) φ
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm, sub_self, add_zero, hzero]
  have h1_zero : ∀ i : Fin (n + 1), c i + (φ₁ i - φ₁ (hnext i)) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h1 i)).mp (hsum_eq φ₁)
    exact fun i => hall i (Finset.mem_univ i)
  have h2_zero : ∀ i : Fin (n + 1), c i + (φ₂ i - φ₂ (hnext i)) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h2 i)).mp (hsum_eq φ₂)
    exact fun i => hall i (Finset.mem_univ i)
  intro i
  have e1 := h1_zero i
  have e2 := h2_zero i
  refine ⟨e1, ?_⟩
  linarith

/-- **Theorem 4 — 2-Cycle One-Way Dissipation Is Pure Gauge Freedom Inside `P(C)`:**
For ANY strictly dissipative 2-cycle (`c01 + c10 > 0`), shifting `d = φ(0) - φ(1)` inside the
feasible polytope `[ -c01, c10 ]` simultaneously realizes:
1. Exact symmetry `D(0→1) = D(1→0) ≥ 0`,
2. Forward-zero asymmetry `D(0→1) = 0 < D(1→0)`, and
3. Reversed asymmetry `D(1→0) = 0 < D(0→1)`. -/
theorem two_cycle_dissipation_gauge_ambiguous (c01 c10 : ℝ) (hpos : 0 < c01 + c10) :
    (∃ d : ℝ, 0 ≤ c01 + d ∧ 0 ≤ c10 - d ∧ c01 + d = c10 - d) ∧
    (∃ d : ℝ, c01 + d = 0 ∧ 0 < c10 - d) ∧
    (∃ d : ℝ, c10 - d = 0 ∧ 0 < c01 + d) := by
  refine ⟨⟨(c10 - c01) / 2, ?_, ?_, ?_⟩,
          ⟨-c01, ?_, ?_⟩,
          ⟨c10, ?_, ?_⟩⟩ <;> linarith

/-- **Theorem 5 — 3-Cycle Chirality Refutes Symmetry Across the Entire Polytope `P(C)`:**
Genuine gauge-invariant directional asymmetry first becomes unavoidable at 3-cycles:
whenever clockwise loop cost differs from counter-clockwise loop cost, NO potential `φ` can
make edge dissipation `edgeDiss C φ` symmetric. -/
theorem three_cycle_chirality_refutes_symmetry
    (C : Fin 3 → Fin 3 → ℝ)
    (hchiral : C 0 1 + C 1 2 + C 2 0 ≠ C 0 2 + C 2 1 + C 1 0) :
    ¬∃ (φ : Fin 3 → ℝ), ∀ u v : Fin 3, edgeDiss C φ u v = edgeDiss C φ v u := by
  rintro ⟨φ, hsym⟩
  have h01 := hsym 0 1
  have h12 := hsym 1 2
  have h20 := hsym 2 0
  unfold edgeDiss at h01 h12 h20
  apply hchiral
  linarith

/-- **Theorem 6 — Exact `M_eval ≠ 0` Frozen-Tangent Plus Deformation-Work Loop Decomposition:**
Along any finite trajectory `(e k, W k)` with active weight deformation `M_eval`, realized total
cost splits identically into the frozen-weight tangent sum at `W_0` plus transient `M_eval`
deformation work; once `W` stabilizes (`∀ k, W k = W_0`), deformation work vanishes identically. -/
theorem deforming_loop_eq_tangent_plus_meval_work {E Ω : Type*} {m : ℕ} (hm : 0 < m)
    (C : E → Ω → ℝ) (e : Fin m → E) (W : Fin m → Ω) :
    let w0 := W ⟨0, hm⟩
    (∑ k : Fin m, C (e k) (W k)) =
      (∑ k : Fin m, C (e k) w0) + (∑ k : Fin m, (C (e k) (W k) - C (e k) w0)) ∧
    ((∀ k : Fin m, W k = w0) →
      (∑ k : Fin m, (C (e k) (W k) - C (e k) w0)) = 0) := by
  intro w0
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  · intro hstab
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hstab k, sub_self]

end Relic.Book1CostPolytopeModern
