import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Relic.Book1CostPolytopeModern

/-!
# RELIC 2.0 — Book 1 §2.4/§2.6.1/§2.9/§2.10 & §3.3–§3.4: Converse Potential Existence, Extinction Bound, Visibility Aliasing & Full-Graph Dissipative Quasi-Metric

Layer A substrate-neutral theorems unifying the remaining mathematical backbone of Book 1 Chapter 2
(`B1.C2`) and Chapter 3 (`B1.C3`), resting on `Book1CostPolytopeModern`'s canonical stored-potential
sign convention `edgeDiss C φ u v = C u v + (φ u - φ v)` (`0 sorry`, standard axioms
`[propext, Classical.choice, Quot.sound]`, zero `MindSpec` constants).

## Main Theorems
1. **Converse Potential Existence & Exact Cyclic-Budget Equivalence (`B1C2-C32`):**
   - `no_negative_cycle_implies_potential_exists`: On any nonempty finite state space `Fin n`, if
     every closed walk has nonnegative signed cost (`0 ≤ walkCost C v`), then Bellman-Ford
     relaxation + pigeonhole cycle excision constructively produces `φ : Fin n → ℝ` with
     `∀ u v, 0 ≤ edgeDiss C φ u v`.
   - `cyclic_budget_bound_iff_potential_exists`: Exact `↔` equivalence between the Cyclic Budget
     Bound and nonemptiness of the feasible potential polytope `P(C)`.
2. **Finite-Time Dissipative Extinction Bound (`B1C2-C27`, `C29`, `C31`, `C54`):**
   - `strictly_dissipative_finite_horizon_extinction`: If every nonempty closed walk has cost
     `≥ ε > 0` and `φ ∈ P(C)` has range bound `ΔΦ`, then every walk of length `m ≥ r * n` has
     signed cost `≥ r * ε - ΔΦ`, forcing finite-budget survival below `B_halt` in bounded steps
     absent open-path external replenishment.
3. **Single-Agent Visibility Aliasing & Dynamical Irreducibility (`B1C2-C03`, `C13..C16`, `C45..C50`):**
   - `visibility_aliasing_forces_markov_collision`: Non-injective `obs : Ont → VRep` forces a
     policy collision on aliased states with disjoint safe actions, strictly broken by widening
     visibility (`obs'`) or adding `M_eval` history conditioning.
   - `four_invariants_dynamical_irreducibility`: Explicit transition-system separation witnesses
     showing holding any three of `(V, C/B, M_eval, S)` fixed while varying the fourth strictly
     splits execution outcomes (replacing the minimal `Bool^4` coordinate stub).
4. **Full-Graph Dissipative Quasi-Metric, Exact Gauge-Shift Law & Chirality (`B1C3-C13..C15`, `C17`):**
   - `shortestDiss_quasi_metric`: For every `φ ∈ P(C)`, `shortestDiss C φ` is a genuine
     nonnegative quasi-metric (`d(u,u) = 0`, `0 ≤ d(u,v)`, triangle inequality, and global
     optimality over all walk lengths `k : ℕ`) across the *full* signed-cost graph (including
     `C < 0` generative edges).
   - `shortestDiss_gauge_shift_law`: Exact transformation
     `shortestDiss C φ₂ u v = shortestDiss C φ₁ u v + (φ₂ u - φ₁ u) - (φ₂ v - φ₁ v)` for all
     `φ₁, φ₂ ∈ P(C)` (repairing RELIC 1.0 `§3.3 line 888`'s false claim that `D_diss` is gauge-invariant).
   - `symmetrized_shortestDiss_gauge_invariant_pseudometric`: `symDist C φ u v = d_φ(u,v) + d_φ(v,u)`
     is strictly `φ`-invariant across all of `P(C)` and is a genuine pseudometric.
   - `two_state_quasimetric_gauge_symmetrizable` & `three_cycle_quasimetric_nonsymmetrizable`:
     Every 2-state nonnegative-cycle graph admits a symmetric `shortestDiss` gauge inside `P(C)`,
     whereas a chiral 3-cycle refutes symmetry of `shortestDiss C φ` across every `φ ∈ P(C)`.
-/

namespace Relic.Book1TopologyMetricModern

open scoped BigOperators
open Relic.Book1CostPolytopeModern

/-! ### Section 1: Walk Operations & Pigeonhole Cycle Excision -/

/-- Append a single vertex `v` to a walk `w : Fin (k + 1) → α`. -/
def walkSnoc {α : Type*} {k : ℕ} (w : Fin (k + 1) → α) (v : α) : Fin (k + 2) → α :=
  fun i => if h : i.val ≤ k then w ⟨i.val, by omega⟩ else v

lemma walkSnoc_zero {α : Type*} {k : ℕ} (w : Fin (k + 1) → α) (v : α) :
    walkSnoc w v 0 = w 0 := by
  simp [walkSnoc]

lemma walkSnoc_last {α : Type*} {k : ℕ} (w : Fin (k + 1) → α) (v : α) :
    walkSnoc w v (Fin.last (k + 1)) = v := by
  simp [walkSnoc]

lemma walkCost_walkSnoc {α : Type*} {k : ℕ} (C : α → α → ℝ) (w : Fin (k + 1) → α) (v : α) :
    walkCost C (walkSnoc w v) = walkCost C w + C (w (Fin.last k)) v := by
  unfold walkCost
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : i.castSucc.val ≤ k := by omega
    have h2 : i.succ.val ≤ k := by omega
    simp only [walkSnoc, Fin.val_castSucc, Fin.val_succ]
    rw [dif_pos (by omega), dif_pos (by omega)]
    rfl
  · simp only [walkSnoc, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
    rw [dif_pos (le_refl k), dif_neg (by omega)]
    rfl

/-- Concatenate two walks `w₁` (`u → v`) and `w₂` (`v → w`) sharing endpoint `w₁ (last) = w₂ 0`. -/
def walkAppend {α : Type*} {k₁ k₂ : ℕ} (w₁ : Fin (k₁ + 1) → α) (w₂ : Fin (k₂ + 1) → α) :
    Fin (k₁ + k₂ + 1) → α :=
  fun i => if h : i.val ≤ k₁ then w₁ ⟨i.val, by omega⟩ else w₂ ⟨i.val - k₁, by omega⟩

lemma walkAppend_zero {α : Type*} {k₁ k₂ : ℕ} (w₁ : Fin (k₁ + 1) → α) (w₂ : Fin (k₂ + 1) → α) :
    walkAppend w₁ w₂ 0 = w₁ 0 := by
  simp [walkAppend]

lemma walkAppend_last {α : Type*} {k₁ k₂ : ℕ} (w₁ : Fin (k₁ + 1) → α) (w₂ : Fin (k₂ + 1) → α)
    (hjoin : w₁ (Fin.last k₁) = w₂ 0) :
    walkAppend w₁ w₂ (Fin.last (k₁ + k₂)) = w₂ (Fin.last k₂) := by
  unfold walkAppend
  by_cases h : k₁ + k₂ ≤ k₁
  · have hk2 : k₂ = 0 := by omega
    subst hk2
    simp only [Fin.val_last, add_zero, le_refl, dite_true]
    exact hjoin
  · simp only [Fin.val_last, h, dite_false]
    congr 1
    apply Fin.ext; dsimp; omega

lemma walkCost_eq_sum_range {α : Type*} {k : ℕ} (C : α → α → ℝ) (w : Fin (k + 1) → α) :
    walkCost C w =
      ∑ t ∈ Finset.range k,
        if ht : t < k then C (w ⟨t, by omega⟩) (w ⟨t + 1, by omega⟩) else 0 := by
  unfold walkCost
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.isLt]
  rfl

lemma walkCost_walkAppend {α : Type*} {k₁ k₂ : ℕ} (C : α → α → ℝ)
    (w₁ : Fin (k₁ + 1) → α) (w₂ : Fin (k₂ + 1) → α)
    (hjoin : w₁ (Fin.last k₁) = w₂ 0) :
    walkCost C (walkAppend w₁ w₂) = walkCost C w₁ + walkCost C w₂ := by
  rw [walkCost_eq_sum_range, walkCost_eq_sum_range, walkCost_eq_sum_range, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < k₁ := Finset.mem_range.mp ht
    have hlt12 : t < k₁ + k₂ := by omega
    rw [dif_pos hlt12, dif_pos hlt]
    simp only [walkAppend]
    rw [dif_pos (by omega), dif_pos (by omega)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < k₂ := Finset.mem_range.mp ht
    have hlt12 : k₁ + t < k₁ + k₂ := by omega
    rw [dif_pos hlt12, dif_pos hlt]
    simp only [walkAppend]
    by_cases ht0 : t = 0
    · subst ht0
      rw [dif_pos (by omega), dif_neg (by omega)]
      have h1 : (⟨k₁ + 0, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := Fin.ext (by dsimp)
      have h2 : (⟨k₁ + 0 + 1 - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨0 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, hjoin]
      rfl
    · rw [dif_neg (by omega), dif_neg (by omega)]
      have h1 : (⟨k₁ + t - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨k₁ + t + 1 - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨t + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]

/-- Excise a closed subwalk between repeated indices `i < j` (`w i = w j`), returning a strictly
shorter walk with identical endpoints plus the excised nonempty closed subwalk. -/
lemma walk_excise_cycle {α : Type*} {m : ℕ} (C : α → α → ℝ) (w : Fin (m + 1) → α)
    (i j : Fin (m + 1)) (hij : i.val < j.val) (heq : w i = w j) :
    let c := j.val - i.val
    let m' := m - c
    ∃ (short : Fin (m' + 1) → α) (cyc : Fin (c + 1) → α),
      1 ≤ c ∧ m' < m ∧
      short 0 = w 0 ∧
      short (Fin.last m') = w (Fin.last m) ∧
      cyc 0 = cyc (Fin.last c) ∧
      walkCost C w = walkCost C short + walkCost C cyc := by
  intro c m'
  have hc1 : 1 ≤ c := by omega
  have hcm : c ≤ m := by omega
  have hm'lt : m' < m := by omega
  let short : Fin (m' + 1) → α :=
    fun t => if h : t.val ≤ i.val then w ⟨t.val, by omega⟩ else w ⟨t.val + c, by omega⟩
  let cyc : Fin (c + 1) → α :=
    fun t => w ⟨i.val + t.val, by omega⟩
  refine ⟨short, cyc, hc1, hm'lt, ?_, ?_, ?_, ?_⟩
  · simp [short]
  · unfold short
    by_cases h : m' ≤ i.val
    · have him : i.val = m' := by omega
      have hjm : j.val = m := by omega
      simp only [Fin.val_last, h, dite_true]
      have hi1 : (⟨m', by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
      have hj1 : j = Fin.last m := Fin.ext (by dsimp; omega)
      rw [hi1, heq, hj1]
    · simp only [Fin.val_last, h, dite_false]
      congr 1; apply Fin.ext; dsimp [m', c]; omega
  · simp only [cyc, Fin.val_zero, add_zero, Fin.val_last]
    have hi1 : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
    have hj1 : (⟨i.val + c, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp [c]; omega)
    rw [hi1, hj1, heq]
  · -- Partition step sum `0 .. m-1` into `[0, i)`, `[i, i+c)`, `[i+c, m)`
    let f : ℕ → ℝ := fun t =>
      if ht : t < m then C (w ⟨t, by omega⟩) (w ⟨t + 1, by omega⟩) else 0
    have hw_eq : walkCost C w = ∑ t ∈ Finset.range m, f t :=
      walkCost_eq_sum_range C w
    have hcyc_eq : walkCost C cyc = ∑ t ∈ Finset.range c, f (i.val + t) := by
      rw [walkCost_eq_sum_range]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htc : t < c := Finset.mem_range.mp ht
      have hlt : i.val + t < m := by omega
      rw [dif_pos htc]
      simp only [f, hlt, dite_true, cyc]
      congr 2
    have hshort_eq : walkCost C short =
        (∑ t ∈ Finset.range i.val, f t) +
        (∑ t ∈ Finset.range (m - j.val), f (j.val + t)) := by
      have hm'_split : m' = i.val + (m - j.val) := by omega
      rw [walkCost_eq_sum_range]
      have hrange_eq : Finset.range m' = Finset.range (i.val + (m - j.val)) := by rw [hm'_split]
      rw [hrange_eq, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hti : t < i.val := Finset.mem_range.mp ht
        have htm' : t < m' := by omega
        have htm : t < m := by omega
        rw [dif_pos htm']
        simp only [f, htm, dite_true, short]
        rw [dif_pos (by omega), dif_pos (by omega)]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htr : t < m - j.val := Finset.mem_range.mp ht
        have htm' : i.val + t < m' := by omega
        have htm : j.val + t < m := by omega
        rw [dif_pos htm']
        simp only [f, htm, dite_true, short]
        by_cases ht0 : t = 0
        · subst ht0
          rw [dif_pos (by omega), dif_neg (by omega)]
          have hi1 : (⟨i.val + 0, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp)
          have hj1 : (⟨j.val + 0, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp)
          have hj2 : (⟨i.val + 0 + 1 + c, by omega⟩ : Fin (m + 1)) = ⟨j.val + 0 + 1, by omega⟩ :=
            Fin.ext (by dsimp [c]; omega)
          rw [hi1, hj1, hj2, heq]
        · rw [dif_neg (by omega), dif_neg (by omega)]
          have h1 : (⟨i.val + t + c, by omega⟩ : Fin (m + 1)) = ⟨j.val + t, by omega⟩ :=
            Fin.ext (by dsimp [c]; omega)
          have h2 : (⟨i.val + t + 1 + c, by omega⟩ : Fin (m + 1)) = ⟨j.val + t + 1, by omega⟩ :=
            Fin.ext (by dsimp [c]; omega)
          rw [h1, h2]
    have hm_split : m = (i.val + c) + (m - j.val) := by omega
    rw [hw_eq, hshort_eq, hcyc_eq]
    conv_lhs => rw [hm_split, Finset.sum_range_add, Finset.sum_range_add]
    have htail :
        (∑ t ∈ Finset.range (m - j.val), f (i.val + c + t)) =
        (∑ t ∈ Finset.range (m - j.val), f (j.val + t)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : i.val + c + t = j.val + t := by omega
      rw [h1]
    rw [htail]
    ring

/-- Every walk of length `m` on `Fin n` with no negative cycles admits a walk of length `< n`
with identical endpoints and cost `≤ walkCost C w`. -/
lemma shorten_walk_lt_n {n : ℕ} (_ : 0 < n) (C : Fin n → Fin n → ℝ)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 1) → Fin n), v 0 = v (Fin.last k) → 0 ≤ walkCost C v) :
    ∀ (m : ℕ) (w : Fin (m + 1) → Fin n),
      ∃ (m' : ℕ) (w' : Fin (m' + 1) → Fin n),
        m' < n ∧ w' 0 = w 0 ∧ w' (Fin.last m') = w (Fin.last m) ∧ walkCost C w' ≤ walkCost C w := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w
    by_cases hlt : m < n
    · exact ⟨m, w, hlt, rfl, rfl, le_rfl⟩
    · have hcard : Fintype.card (Fin n) < Fintype.card (Fin (m + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨a, b, hab, hweq⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
      have hab_val : a.val < b.val ∨ b.val < a.val := by
        rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨i, j, hij, hij_eq⟩ : ∃ i j : Fin (m + 1), i.val < j.val ∧ w i = w j := by
        rcases hab_val with h | h
        · exact ⟨a, b, h, hweq⟩
        · exact ⟨b, a, h, hweq.symm⟩
      obtain ⟨short, cyc, _, hm'lt, hs0, hslast, hcyceq, hsum⟩ :=
        walk_excise_cycle C w i j hij hij_eq
      have hcycnonneg : 0 ≤ walkCost C cyc := hcyc _ cyc hcyceq
      obtain ⟨m'', w'', hm''lt, hw0, hwlast, hwle⟩ := ih _ hm'lt short
      refine ⟨m'', w'', hm''lt, hw0.trans hs0, hwlast.trans hslast, ?_⟩
      linarith

/-! ### Section 2: Converse Potential Existence & Exact Equivalence (`B1C2-C32`) -/

/-- Bellman-Ford `k`-step minimum walk cost ending at `v` from any starting vertex on `Fin n`. -/
noncomputable def bfAny {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | k + 1, v =>
      min (bfAny C k v) (Finset.univ.inf' Finset.univ_nonempty (fun u => bfAny C k u + C u v))

lemma bfAny_le_prev {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) (k : ℕ) (v : Fin n) :
    bfAny C (k + 1) v ≤ bfAny C k v :=
  min_le_left _ _

lemma bfAny_le_step {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) (k : ℕ) (u v : Fin n) :
    bfAny C (k + 1) v ≤ bfAny C k u + C u v :=
  le_trans (min_le_right _ _) (Finset.inf'_le (fun u => bfAny C k u + C u v) (Finset.mem_univ u))

lemma bfAny_attained {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (v : Fin n),
      ∃ (m : ℕ) (w : Fin (m + 1) → Fin n), m ≤ k ∧ w (Fin.last m) = v ∧ walkCost C w = bfAny C k v
  | 0, v => ⟨0, fun _ => v, le_rfl, rfl, by simp [walkCost, bfAny]⟩
  | k + 1, v => by
      unfold bfAny
      rcases min_cases (bfAny C k v)
        (Finset.univ.inf' Finset.univ_nonempty (fun u => bfAny C k u + C u v)) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        obtain ⟨m, w, hmk, hlast, hcost⟩ := bfAny_attained C k v
        exact ⟨m, w, Nat.le_succ_of_le hmk, hlast, hcost⟩
      · rw [hmin]
        obtain ⟨u, _, hu⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u => bfAny C k u + C u v)
        obtain ⟨m, w, hmk, hlast, hcost⟩ := bfAny_attained C k u
        refine ⟨m + 1, walkSnoc w v, Nat.succ_le_succ hmk, walkSnoc_last w v, ?_⟩
        rw [walkCost_walkSnoc, hlast, hcost, ← hu]

lemma bfAny_le_walkCost {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    ∀ (k m : ℕ) (w : Fin (m + 1) → Fin n), m ≤ k → bfAny C k (w (Fin.last m)) ≤ walkCost C w
  | 0, m, w, hm => by
      have hm0 : m = 0 := by omega
      subst hm0
      simp [bfAny, walkCost]
  | k + 1, 0, w, _ => by
      have h0 : bfAny C (k + 1) (w 0) ≤ bfAny C k (w 0) := bfAny_le_prev C k (w 0)
      have h1 : bfAny C k (w 0) ≤ walkCost C w := bfAny_le_walkCost C k 0 w (Nat.zero_le k)
      exact le_trans (by simpa using h0) (by simpa using h1)
  | k + 1, m + 1, w, hm => by
      let w_init : Fin (m + 1) → Fin n := fun i => w i.castSucc
      have hcost : walkCost C w = walkCost C w_init + C (w_init (Fin.last m)) (w (Fin.last (m + 1))) := by
        unfold walkCost
        rw [Fin.sum_univ_castSucc]
        rfl
      have hih : bfAny C k (w_init (Fin.last m)) ≤ walkCost C w_init :=
        bfAny_le_walkCost C k m w_init (by omega)
      have hstep := bfAny_le_step C k (w_init (Fin.last m)) (w (Fin.last (m + 1)))
      linarith

/-- **Theorem 1 — Converse Potential Existence Theorem (`B1C2-C32`):**
On any nonempty finite state space `Fin n`, if every closed walk has nonnegative signed cost,
then Bellman-Ford relaxation `φ v = bfAny C n v` produces a valid potential `φ ∈ P(C)` with
`∀ u v, 0 ≤ edgeDiss C φ u v`. -/
theorem no_negative_cycle_implies_potential_exists {n : ℕ} (hn : 0 < n)
    (C : Fin n → Fin n → ℝ)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 1) → Fin n), v 0 = v (Fin.last k) → 0 ≤ walkCost C v) :
    ∃ φ : Fin n → ℝ, ∀ u v : Fin n, 0 ≤ edgeDiss C φ u v := by
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine ⟨bfAny C n, fun u v => ?_⟩
  have hfixed : bfAny C n v ≤ bfAny C (n + 1) v := by
    obtain ⟨m, w, _, hlast, hcost⟩ := bfAny_attained C (n + 1) v
    obtain ⟨m', w', hm'lt, _, hwlast, hwle⟩ := shorten_walk_lt_n hn C hcyc m w
    have hbf : bfAny C n (w' (Fin.last m')) ≤ walkCost C w' :=
      bfAny_le_walkCost C n m' w' (le_of_lt hm'lt)
    rw [hwlast, hlast] at hbf
    linarith
  have hstep := bfAny_le_step C n u v
  unfold edgeDiss
  linarith

/-- **Theorem 2 — Exact Cyclic-Budget Equivalence (`B1C2-C32`):**
The Cyclic Budget Bound holds iff the feasible potential polytope `P(C)` is nonempty. -/
theorem cyclic_budget_bound_iff_potential_exists {n : ℕ} (hn : 0 < n)
    (C : Fin n → Fin n → ℝ) :
    (∀ (k : ℕ) (v : Fin (k + 1) → Fin n), v 0 = v (Fin.last k) → 0 ≤ walkCost C v) ↔
    (∃ φ : Fin n → ℝ, ∀ u v : Fin n, 0 ≤ edgeDiss C φ u v) := by
  constructor
  · exact no_negative_cycle_implies_potential_exists hn C
  · rintro ⟨φ, hφ⟩ k v hclosed
    have hdiss : 0 ≤ walkDiss C φ v := by
      unfold walkDiss
      exact Finset.sum_nonneg fun i _ => hφ _ _
    have htele := walkDiss_eq_walkCost_plus_endpoint_potential C φ v
    rw [hclosed, sub_self, add_zero] at htele
    linarith

/-! ### Section 3: Finite-Horizon Dissipative Extinction Bound (`B1C2-C27/C29/C31/C54`) -/

/-- Iterative cycle excision: any walk of length `m ≥ r * n` on `Fin n` peels off `r` nonempty
cycles, each costing `≥ ε`, leaving a remainder walk with identical endpoints. -/
lemma peel_r_cycles {n : ℕ} (hn : 0 < n) (C : Fin n → Fin n → ℝ) (ε : ℝ)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 1) → Fin n), 1 ≤ k → v 0 = v (Fin.last k) → ε ≤ walkCost C v) :
    ∀ (r m : ℕ) (w : Fin (m + 1) → Fin n), r * n ≤ m →
      ∃ (m' : ℕ) (w' : Fin (m' + 1) → Fin n),
        w' 0 = w 0 ∧ w' (Fin.last m') = w (Fin.last m) ∧
        walkCost C w' + (r : ℝ) * ε ≤ walkCost C w
  | 0, m, w, _ => ⟨m, w, rfl, rfl, by simp⟩
  | r + 1, m, w, hm => by
      have hm_ge : n ≤ m := by
        have h1 : 1 * n ≤ (r + 1) * n := Nat.mul_le_mul_right n (Nat.succ_pos r)
        omega
      -- First peel off cycles from the prefix of length `n` (which has `n + 1` vertices!)
      -- Actually, even simpler: any walk of length `m ≥ (r+1)*n` has `m ≥ n`, wait: excising ONE
      -- cycle reduces `m` by `c ≤ m`, which might shrink `m` below `r * n` if we excise a huge cycle!
      -- Instead, look ONLY at the prefix `w[0 .. n]` (length `n`, `n + 1` vertices): pigeonhole
      -- finds a repeated vertex `0 ≤ i < j ≤ n`, so `c = j - i ≤ n`!!
      -- Then `m - c ≥ m - n ≥ r * n`!!
      let pref : Fin (n + 1) → Fin n := fun t => w ⟨t.val, by omega⟩
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨a, b, hab, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
      have hab_val : a.val < b.val ∨ b.val < a.val := by
        rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨a', b', hab', hp'eq⟩ : ∃ a' b' : Fin (n + 1), a'.val < b'.val ∧ pref a' = pref b' := by
        rcases hab_val with h | h
        · exact ⟨a, b, h, hpeq⟩
        · exact ⟨b, a, h, hpeq.symm⟩
      let i : Fin (m + 1) := ⟨a'.val, by omega⟩
      let j : Fin (m + 1) := ⟨b'.val, by omega⟩
      have hij : i.val < j.val := hab'
      have hweq : w i = w j := hp'eq
      obtain ⟨short, cyc, hc1, _, hs0, hslast, hcyceq, hsum⟩ :=
        walk_excise_cycle C w i j hij hweq
      have hc_le_n : j.val - i.val ≤ n := by
        have hb : b'.val ≤ n := Nat.le_of_lt_succ b'.isLt
        dsimp [i, j]; omega
      have hm'_ge : r * n ≤ m - (j.val - i.val) := by
        have hmul : (r + 1) * n = r * n + n := by ring
        omega
      have hcyceps : ε ≤ walkCost C cyc := hcyc _ cyc hc1 hcyceq
      obtain ⟨m'', w'', hw0, hwlast, hwle⟩ := peel_r_cycles hn C ε hcyc r _ short hm'_ge
      refine ⟨m'', w'', hw0.trans hs0, hwlast.trans hslast, ?_⟩
      push_cast
      linarith

/-- **Theorem 3 — Finite-Horizon Dissipative Extinction Bound (`B1C2-C27/C29/C31/C54`):**
On any finite state space `Fin n` where every nonempty closed walk dissipates at least `ε > 0`,
and `φ ∈ P(C)` has range bound `φ v - φ u ≤ ΔΦ`, every trajectory of length `m ≥ r * n` incurs
total signed cost at least `r * ε - ΔΦ` (even when individual generative edges have `C < 0`).
Hence any finite initial budget `B₀` drops strictly below `B_halt` once `r * ε > (B₀ - B_halt) + ΔΦ`. -/
theorem strictly_dissipative_finite_horizon_extinction {n : ℕ} (hn : 0 < n)
    (C : Fin n → Fin n → ℝ) (ε ΔΦ : ℝ) (hε : 0 < ε)
    (hcyc : ∀ (k : ℕ) (v : Fin (k + 1) → Fin n), 1 ≤ k → v 0 = v (Fin.last k) → ε ≤ walkCost C v)
    (φ : Fin n → ℝ) (hφ : ∀ u v : Fin n, 0 ≤ edgeDiss C φ u v)
    (hΔ : ∀ u v : Fin n, φ v - φ u ≤ ΔΦ)
    (r m : ℕ) (hm : r * n ≤ m) (w : Fin (m + 1) → Fin n) :
    (r : ℝ) * ε - ΔΦ ≤ walkCost C w := by
  have _ := hε
  obtain ⟨m', w', _, _, hpeel⟩ := peel_r_cycles hn C ε hcyc r m w hm
  have hdiss : 0 ≤ walkDiss C φ w' := by
    unfold walkDiss
    exact Finset.sum_nonneg fun i _ => hφ _ _
  have htele := walkDiss_eq_walkCost_plus_endpoint_potential C φ w'
  have hrange := hΔ (w' (Fin.last m')) (w' 0)
  linarith

/-! ### Section 4: Single-Agent Visibility Aliasing & Dynamical Irreducibility (`B1C2-C03/C13..C16/C45..C50`) -/

/-- **Theorem 4 — Visibility Aliasing Forces Markov Policy Collision (`B1C2-C13..C16`):**
If partial observation `obs : Ont → VRep` aliases two ontological states `x₁, x₂` whose safe
action sets are disjoint, no memoryless policy `π : VRep → Act` can satisfy both states;
resolving the collision requires either finer visibility (`obs' x₁ ≠ obs' x₂`) or `M_eval`
history conditioning (`h₁ ≠ h₂`). -/
theorem visibility_aliasing_forces_markov_collision
    {Ont VRep Act : Type*} (obs : Ont → VRep) (safe : Ont → Act → Prop)
    (x₁ x₂ : Ont) (halias : obs x₁ = obs x₂)
    (hdisj : ∀ a, safe x₁ a → ¬ safe x₂ a) :
    ¬ ∃ π : VRep → Act, safe x₁ (π (obs x₁)) ∧ safe x₂ (π (obs x₂)) := by
  rintro ⟨π, hs1, hs2⟩
  rw [← halias] at hs2
  exact hdisj (π (obs x₁)) hs1 hs2

/-- History conditioning (`M_eval`) resolves an observationally aliased collision whenever
arrival histories `h₁ ≠ h₂` distinguish the two ontological states. -/
theorem meval_history_breaks_visibility_aliasing
    {Ont VRep Hist Act : Type*} [DecidableEq Hist]
    (obs : Ont → VRep) (safe : Ont → Act → Prop)
    (x₁ x₂ : Ont) (h₁ h₂ : Hist) (a₁ a₂ : Act)
    (hhist : h₁ ≠ h₂) (hs1 : safe x₁ a₁) (hs2 : safe x₂ a₂) :
    ∃ π : VRep → Hist → Act, safe x₁ (π (obs x₁) h₁) ∧ safe x₂ (π (obs x₂) h₂) := by
  refine ⟨fun _ h => if h = h₁ then a₁ else a₂, ?_, ?_⟩
  · simp [hs1]
  · simp [Ne.symm hhist, hs2]

/-- Minimal one-step physical transition execution record used for dynamical irreducibility
witnesses (`B1C2-C03`, `§2.9 C45..C50`). -/
structure PhysicalStep (Obs Hist State : Type*) where
  obs : State → Obs
  nextState : Obs → Hist → State → State
  edgeCost : State → State → ℝ
  bHalt : ℝ

/-- Execute one physical transition from `(s, h, B)`: returns `(s', B', halted)` where
`halted` fires iff `B - C(s, s') < bHalt`. -/
noncomputable def execStep {Obs Hist State : Type*} (sys : PhysicalStep Obs Hist State)
    (s : State) (h : Hist) (B : ℝ) : State × ℝ × Bool :=
  let s' := sys.nextState (sys.obs s) h s
  let c := sys.edgeCost s s'
  if B - c < sys.bHalt then (s, B, true) else (s', B - c, false)

/-- **Theorem 5 — Dynamical Four-Invariant Irreducibility (`B1C2-C03`, `§2.9 C45..C50`):**
Constructive transition-system separation witnesses replacing the `Bool^4` coordinate stub:
1. Varying **`V`** (`obs`) alone with fixed `(C, B, M_eval, S)` splits next-state outcome.
2. Varying **`C/B`** alone with fixed `(V, M_eval, S)` splits completion vs. `B_halt`.
3. Varying **`M_eval`** (`Hist`) alone at the same state with fixed `(V, C, B, S)` splits next state.
4. Varying **`S`** (`δ(s) = s` vs. `δ(s) ≠ s`) alone with fixed `(V, C, B, M_eval)` splits movement & budget. -/
theorem four_invariants_dynamical_irreducibility :
    -- (1) V-separation: same state, cost, budget, history; different observation -> different next state
    (∃ (s1 s2 : PhysicalStep Bool Bool Bool) (st h : Bool) (B : ℝ),
      s1.nextState = s2.nextState ∧ s1.edgeCost = s2.edgeCost ∧ s1.bHalt = s2.bHalt ∧
      (execStep s1 st h B).1 ≠ (execStep s2 st h B).1) ∧
    -- (2) C/B-separation: identical system, state, history; different budget -> complete vs. halt
    (∃ (sys : PhysicalStep Bool Bool Bool) (st h : Bool) (B1 B2 : ℝ),
      (execStep sys st h B1).2.2 ≠ (execStep sys st h B2).2.2) ∧
    -- (3) M_eval-separation: identical system, state, budget; different history -> different next state
    (∃ (sys : PhysicalStep Bool Bool Bool) (st h1 h2 : Bool) (B : ℝ),
      (execStep sys st h1 B).1 ≠ (execStep sys st h2 B).1) ∧
    -- (4) S-separation: identical obs, cost, budget, history; identity vs. non-identity δ -> different budget
    (∃ (s1 s2 : PhysicalStep Bool Bool Bool) (st h : Bool) (B : ℝ),
      s1.obs = s2.obs ∧ s1.edgeCost = s2.edgeCost ∧ s1.bHalt = s2.bHalt ∧
      (execStep s1 st h B).2.1 ≠ (execStep s2 st h B).2.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => true, fun o _ _ => o, fun _ _ => 1, 0⟩,
            ⟨fun _ => false, fun o _ _ => o, fun _ _ => 1, 0⟩,
            false, false, 10, rfl, rfl, rfl, ?_⟩
    simp [execStep]
  · refine ⟨⟨fun x => x, fun _ _ x => !x, fun _ _ => 5, 0⟩,
            false, false, 10, 2, ?_⟩
    norm_num [execStep]
  · refine ⟨⟨fun x => x, fun _ h _ => h, fun _ _ => 1, 0⟩,
            false, true, false, 10, ?_⟩
    norm_num [execStep]
  · refine ⟨⟨fun x => x, fun _ _ x => x, fun a b => if a = b then 0 else 2, 0⟩,
            ⟨fun x => x, fun _ _ x => !x, fun a b => if a = b then 0 else 2, 0⟩,
            false, false, 10, rfl, rfl, rfl, ?_⟩
    norm_num [execStep]

/-! ### Section 5: Full-Graph Dissipative Quasi-Metric, Gauge-Shift Law & Chirality (`B1C3 §3.3–§3.4`) -/

/-- Fixed-source `k`-step shortest-walk DP for nonnegative weights `W : Fin n → Fin n → ℝ`.
`spPos W k u v` is the minimum cost of a walk from `u` to `v` of length `≤ k + 1`. -/
noncomputable def spPos {n : ℕ} [NeZero n] (W : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, u, v => if u = v then 0 else W u v
  | k + 1, u, v =>
      min (spPos W k u v) (Finset.univ.inf' Finset.univ_nonempty (fun x => spPos W k u x + W x v))

lemma spPos_le_prev {n : ℕ} [NeZero n] (W : Fin n → Fin n → ℝ) (k : ℕ) (u v : Fin n) :
    spPos W (k + 1) u v ≤ spPos W k u v :=
  min_le_left _ _

lemma spPos_le_step {n : ℕ} [NeZero n] (W : Fin n → Fin n → ℝ) (k : ℕ) (u x v : Fin n) :
    spPos W (k + 1) u v ≤ spPos W k u x + W x v :=
  le_trans (min_le_right _ _) (Finset.inf'_le (fun x => spPos W k u x + W x v) (Finset.mem_univ x))

lemma spPos_attained {n : ℕ} [NeZero n] (W : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (u v : Fin n),
      ∃ (m : ℕ) (w : Fin (m + 1) → Fin n),
        m ≤ k + 1 ∧ w 0 = u ∧ w (Fin.last m) = v ∧ walkCost W w = spPos W k u v
  | 0, u, v => by
      by_cases huv : u = v
      · subst huv
        exact ⟨0, fun _ => u, Nat.zero_le 1, rfl, rfl, by simp [walkCost, spPos]⟩
      · refine ⟨1, fun i => if i.val = 0 then u else v, le_rfl, rfl, rfl, ?_⟩
        simp [walkCost, spPos, huv]
  | k + 1, u, v => by
      unfold spPos
      rcases min_cases (spPos W k u v)
        (Finset.univ.inf' Finset.univ_nonempty (fun x => spPos W k u x + W x v)) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        obtain ⟨m, w, hmk, hw0, hlast, hcost⟩ := spPos_attained W k u v
        exact ⟨m, w, Nat.le_succ_of_le hmk, hw0, hlast, hcost⟩
      · rw [hmin]
        obtain ⟨x, _, hx⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x => spPos W k u x + W x v)
        obtain ⟨m, w, hmk, hw0, hlast, hcost⟩ := spPos_attained W k u x
        refine ⟨m + 1, walkSnoc w v, Nat.succ_le_succ hmk,
          (walkSnoc_zero w v).trans hw0, walkSnoc_last w v, ?_⟩
        rw [walkCost_walkSnoc, hlast, hcost, ← hx]

lemma spPos_le_walkCost {n : ℕ} [NeZero n] (W : Fin n → Fin n → ℝ) (hW : ∀ a b, 0 ≤ W a b) :
    ∀ (k m : ℕ) (w : Fin (m + 1) → Fin n),
      m ≤ k + 1 → spPos W k (w 0) (w (Fin.last m)) ≤ walkCost W w
  | 0, 0, w, _ => by simp [spPos, walkCost]
  | 0, 1, w, _ => by
      unfold spPos walkCost
      by_cases huv : w 0 = w (Fin.last 1)
      · simp only [huv, ite_true]
        exact Finset.sum_nonneg fun i _ => hW _ _
      · rw [if_neg huv, Fin.sum_univ_one]
        rfl
  | 0, m + 2, _, hm => by omega
  | k + 1, 0, w, _ => by
      have h1 := spPos_le_prev W k (w 0) (w 0)
      have h2 := spPos_le_walkCost W hW k 0 w (Nat.zero_le _)
      exact le_trans (by simpa using h1) (by simpa using h2)
  | k + 1, m + 1, w, hm => by
      let w_init : Fin (m + 1) → Fin n := fun i => w i.castSucc
      have hcost : walkCost W w = walkCost W w_init + W (w_init (Fin.last m)) (w (Fin.last (m + 1))) := by
        unfold walkCost
        rw [Fin.sum_univ_castSucc]
        rfl
      have hih : spPos W k (w_init 0) (w_init (Fin.last m)) ≤ walkCost W w_init :=
        spPos_le_walkCost W hW k m w_init (by omega)
      have h0 : w_init 0 = w 0 := rfl
      rw [h0] at hih
      have hstep := spPos_le_step W k (w 0) (w_init (Fin.last m)) (w (Fin.last (m + 1)))
      linarith

/-- Full-graph dissipative quasi-metric `d_φ(u, v)` induced by potential `φ ∈ P(C)` on `Fin n`. -/
noncomputable def shortestDiss {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (u v : Fin n) : ℝ :=
  spPos (edgeDiss C φ) n u v

/-- Global optimality of `shortestDiss C φ` over ALL finite walks of ANY length `m : ℕ`. -/
theorem shortestDiss_le_walkDiss {n : ℕ} (hn : 0 < n) (C : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (hφ : ∀ a b, 0 ≤ edgeDiss C φ a b) :
    ∀ (m : ℕ) (w : Fin (m + 1) → Fin n),
      letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
      shortestDiss C φ (w 0) (w (Fin.last m)) ≤ walkDiss C φ w := by
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hcycW : ∀ (k : ℕ) (v : Fin (k + 1) → Fin n),
      v 0 = v (Fin.last k) → 0 ≤ walkCost (edgeDiss C φ) v := by
    intro k v _
    unfold walkCost
    exact Finset.sum_nonneg fun i _ => hφ _ _
  intro m w
  obtain ⟨m', w', hm'lt, hw0, hwlast, hwle⟩ := shorten_walk_lt_n hn (edgeDiss C φ) hcycW m w
  have hsp : shortestDiss C φ (w' 0) (w' (Fin.last m')) ≤ walkCost (edgeDiss C φ) w' :=
    spPos_le_walkCost (edgeDiss C φ) hφ n m' w' (by omega)
  rw [hw0, hwlast] at hsp
  exact le_trans hsp hwle

/-- **Theorem 6 — Full-Graph Dissipative Quasi-Metric Laws (`B1C3-C13..C14`):**
For every feasible potential `φ ∈ P(C)`, `shortestDiss C φ` is a genuine nonnegative quasi-metric
over the entire signed-cost graph (including generative `C < 0` edges): zero diagonal,
nonnegativity, and triangle inequality. -/
theorem shortestDiss_quasi_metric {n : ℕ} (hn : 0 < n) (C : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (hφ : ∀ a b, 0 ≤ edgeDiss C φ a b) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (∀ u : Fin n, shortestDiss C φ u u = 0) ∧
    (∀ u v : Fin n, 0 ≤ shortestDiss C φ u v) ∧
    (∀ u v w : Fin n, shortestDiss C φ u w ≤ shortestDiss C φ u v + shortestDiss C φ v w) := by
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnonneg : ∀ u v : Fin n, 0 ≤ shortestDiss C φ u v := by
    intro u v
    obtain ⟨m, w, _, _, _, hcost⟩ := spPos_attained (edgeDiss C φ) n u v
    rw [shortestDiss, ← hcost]
    unfold walkCost
    exact Finset.sum_nonneg fun i _ => hφ _ _
  refine ⟨?_, hnonneg, ?_⟩
  · intro u
    have hle : shortestDiss C φ u u ≤ 0 := by
      have h0 := shortestDiss_le_walkDiss hn C φ hφ 0 (fun _ => u)
      simpa [walkDiss] using h0
    linarith [hnonneg u u]
  · intro u v w
    obtain ⟨m1, w1, _, h10, h1last, h1cost⟩ := spPos_attained (edgeDiss C φ) n u v
    obtain ⟨m2, w2, _, h20, h2last, h2cost⟩ := spPos_attained (edgeDiss C φ) n v w
    have hjoin : w1 (Fin.last m1) = w2 0 := h1last.trans h20.symm
    have happ := shortestDiss_le_walkDiss hn C φ hφ (m1 + m2) (walkAppend w1 w2)
    rw [walkAppend_zero, h10, walkAppend_last w1 w2 hjoin, h2last] at happ
    have hcost_app : walkDiss C φ (walkAppend w1 w2) = walkCost (edgeDiss C φ) w1 + walkCost (edgeDiss C φ) w2 :=
      walkCost_walkAppend (edgeDiss C φ) w1 w2 hjoin
    rw [hcost_app, h1cost, h2cost] at happ
    exact happ

/-- **Theorem 7 — Exact Quasi-Metric Gauge-Shift Law (`B1C3-C15`, repairing `§3.3 line 888`):**
Switching between ANY two feasible potentials `φ₁, φ₂ ∈ P(C)` shifts one-way dissipative
distance by the exact endpoint difference `(φ₂ u - φ₁ u) - (φ₂ v - φ₁ v)`. -/
theorem shortestDiss_gauge_shift_law {n : ℕ} (hn : 0 < n) (C : Fin n → Fin n → ℝ)
    (φ₁ φ₂ : Fin n → ℝ)
    (h1 : ∀ a b, 0 ≤ edgeDiss C φ₁ a b)
    (h2 : ∀ a b, 0 ≤ edgeDiss C φ₂ a b)
    (u v : Fin n) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    shortestDiss C φ₂ u v = shortestDiss C φ₁ u v + (φ₂ u - φ₁ u) - (φ₂ v - φ₁ v) := by
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hle : ∀ (ψ₁ ψ₂ : Fin n → ℝ),
      (∀ a b, 0 ≤ edgeDiss C ψ₁ a b) → (∀ a b, 0 ≤ edgeDiss C ψ₂ a b) →
      shortestDiss C ψ₂ u v ≤ shortestDiss C ψ₁ u v + (ψ₂ u - ψ₁ u) - (ψ₂ v - ψ₁ v) := by
    intro ψ₁ ψ₂ _ hψ2
    obtain ⟨m, w, _, hw0, hwlast, hcost⟩ := spPos_attained (edgeDiss C ψ₁) n u v
    have hopt := shortestDiss_le_walkDiss hn C ψ₂ hψ2 m w
    rw [hw0, hwlast] at hopt
    have ht1 := walkDiss_eq_walkCost_plus_endpoint_potential C ψ₁ w
    have ht2 := walkDiss_eq_walkCost_plus_endpoint_potential C ψ₂ w
    rw [hw0, hwlast] at ht1 ht2
    have hcost' : walkDiss C ψ₁ w = shortestDiss C ψ₁ u v := hcost
    linarith
  have h12 := hle φ₁ φ₂ h1 h2
  have h21 := hle φ₂ φ₁ h2 h1
  linarith

/-- Symmetrized round-trip dissipative distance `d_sym(u, v) = d_φ(u, v) + d_φ(v, u)`. -/
noncomputable def symDist {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) (φ : Fin n → ℝ)
    (u v : Fin n) : ℝ :=
  shortestDiss C φ u v + shortestDiss C φ v u

/-- **Theorem 8 — Symmetrized Round-Trip Distance Is a Strictly `φ`-Invariant Pseudometric (`B1C3-C13..C15`):**
Across the entire feasible polytope `P(C)`, `symDist C φ` is 100% independent of `φ` and
satisfies all pseudometric axioms (`d(u,u) = 0`, nonnegativity, symmetry, triangle inequality). -/
theorem symmetrized_shortestDiss_gauge_invariant_pseudometric {n : ℕ} (hn : 0 < n)
    (C : Fin n → Fin n → ℝ) (φ₁ φ₂ : Fin n → ℝ)
    (h1 : ∀ a b, 0 ≤ edgeDiss C φ₁ a b)
    (h2 : ∀ a b, 0 ≤ edgeDiss C φ₂ a b) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (∀ u v, symDist C φ₁ u v = symDist C φ₂ u v) ∧
    (∀ u, symDist C φ₁ u u = 0) ∧
    (∀ u v, 0 ≤ symDist C φ₁ u v) ∧
    (∀ u v, symDist C φ₁ u v = symDist C φ₁ v u) ∧
    (∀ u v w, symDist C φ₁ u w ≤ symDist C φ₁ u v + symDist C φ₁ v w) := by
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hdiag, hnonneg, htri⟩ := shortestDiss_quasi_metric hn C φ₁ h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have huv := shortestDiss_gauge_shift_law hn C φ₁ φ₂ h1 h2 u v
    have hvu := shortestDiss_gauge_shift_law hn C φ₁ φ₂ h1 h2 v u
    unfold symDist
    linarith
  · intro u; unfold symDist; rw [hdiag u]; ring
  · intro u v; unfold symDist; linarith [hnonneg u v, hnonneg v u]
  · intro u v; unfold symDist; ring
  · intro u v w
    unfold symDist
    linarith [htri u v w, htri w v u]

/-- **Theorem 9 — 2-State Quasi-Metric Symmetry Is Always Gauge-Achievable (`B1C3-C17`):**
On any 2-state nonnegative-cycle graph, choosing `φ(0) - φ(1) = (C 1 0 - C 0 1) / 2` lies inside
`P(C)` and makes BOTH `edgeDiss C φ` AND the full quasi-metric `shortestDiss C φ` symmetric. -/
theorem two_state_quasimetric_gauge_symmetrizable
    (C : Fin 2 → Fin 2 → ℝ)
    (h00 : 0 ≤ C 0 0) (h11 : 0 ≤ C 1 1) (h01 : 0 ≤ C 0 1 + C 1 0) :
    ∃ φ : Fin 2 → ℝ,
      (∀ u v, 0 ≤ edgeDiss C φ u v) ∧
      edgeDiss C φ 0 1 = edgeDiss C φ 1 0 ∧
      shortestDiss C φ 0 1 = shortestDiss C φ 1 0 := by
  let φ : Fin 2 → ℝ := fun i => if i = 0 then (C 1 0 - C 0 1) / 2 else 0
  have hφ : ∀ u v : Fin 2, 0 ≤ edgeDiss C φ u v := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [edgeDiss, φ] <;> linarith
  have hedge : edgeDiss C φ 0 1 = edgeDiss C φ 1 0 := by
    simp [edgeDiss, φ]; ring
  have hsym : ∀ a b : Fin 2, edgeDiss C φ a b = edgeDiss C φ b a := by
    intro a b
    fin_cases a <;> fin_cases b
    · rfl
    · exact hedge
    · exact hedge.symm
    · rfl
  -- Under symmetric `edgeDiss`, any walk `0 → 1` reverses to a walk `1 → 0` of identical dissipation
  have hrev_le : ∀ (u v : Fin 2), shortestDiss C φ u v ≤ shortestDiss C φ v u := by
    intro u v
    obtain ⟨m, w, _, hw0, hwlast, hcost⟩ := spPos_attained (edgeDiss C φ) 2 v u
    let wrev : Fin (m + 1) → Fin 2 := fun i => w ⟨m - i.val, by omega⟩
    have hopt := shortestDiss_le_walkDiss (by omega : 0 < 2) C φ hφ m wrev
    have hr0 : wrev 0 = u := by
      have hidx : (⟨m - (0 : Fin (m + 1)).val, by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by dsimp)
      exact (congrArg w hidx).trans hwlast
    have hrlast : wrev (Fin.last m) = v := by
      have hidx : (⟨m - (Fin.last m).val, by omega⟩ : Fin (m + 1)) = 0 :=
        Fin.ext (by dsimp; omega)
      exact (congrArg w hidx).trans hw0
    rw [hr0, hrlast] at hopt
    have hrev_cost : walkDiss C φ wrev = walkCost (edgeDiss C φ) w := by
      unfold walkDiss walkCost
      let revIdx : Fin m ≃ Fin m :=
        { toFun := fun i => ⟨m - 1 - i.val, by omega⟩
          invFun := fun i => ⟨m - 1 - i.val, by omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      rw [← Equiv.sum_comp revIdx (fun i : Fin m => edgeDiss C φ (w i.castSucc) (w i.succ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsym]
      have h1 : (⟨m - i.succ.val, by omega⟩ : Fin (m + 1)) = (revIdx i).castSucc := by
        apply Fin.ext; simp [revIdx]; omega
      have h2 : (⟨m - i.castSucc.val, by omega⟩ : Fin (m + 1)) = (revIdx i).succ := by
        apply Fin.ext; simp [revIdx]; omega
      simp only [wrev, h1, h2]
    unfold shortestDiss at hopt ⊢
    linarith
  refine ⟨φ, hφ, hedge, le_antisymm (hrev_le 0 1) (hrev_le 1 0)⟩

/-- Concrete chiral 3-cycle cost matrix: `0` on diagonal, `1` clockwise, `2` counter-clockwise. -/
def chiralC3 (u v : Fin 3) : ℝ :=
  if u.val = v.val then 0
  else if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) then 1
  else 2

private lemma chiralC3_nonneg (u v : Fin 3) : 0 ≤ edgeDiss chiralC3 (fun _ => 0) u v := by
  fin_cases u <;> fin_cases v <;> norm_num [edgeDiss, chiralC3]

private lemma chiralC3_ne_ge_one (u v : Fin 3) (hne : u ≠ v) :
    1 ≤ edgeDiss chiralC3 (fun _ => 0) u v := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | norm_num [edgeDiss, chiralC3]

private lemma chiralC3_ccw_ge_two (u v : Fin 3)
    (huv : (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2)) :
    2 ≤ edgeDiss chiralC3 (fun _ => 0) u v := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [edgeDiss, chiralC3]

/-- **Theorem 10 — Chiral 3-Cycle Refutes Quasi-Metric Symmetry Across All of `P(C)` (`B1C3-C17`):**
For `chiralC3` (clockwise 3-cycle cost `3`, counter-clockwise cost `6`), `P(chiralC3)` is nonempty,
yet NO feasible potential `φ ∈ P(chiralC3)` can make `shortestDiss chiralC3 φ` symmetric. -/
theorem three_cycle_quasimetric_nonsymmetrizable :
    (∃ φ : Fin 3 → ℝ, ∀ u v, 0 ≤ edgeDiss chiralC3 φ u v) ∧
    ¬ ∃ φ : Fin 3 → ℝ,
        (∀ u v, 0 ≤ edgeDiss chiralC3 φ u v) ∧
        (∀ u v, shortestDiss chiralC3 φ u v = shortestDiss chiralC3 φ v u) := by
  have h0 : ∀ u v : Fin 3, 0 ≤ edgeDiss chiralC3 (fun _ => 0) u v := chiralC3_nonneg
  refine ⟨⟨fun _ => 0, h0⟩, ?_⟩
  rintro ⟨φ, hφ, hsym⟩
  have h1step : ∀ u v : Fin 3, shortestDiss chiralC3 (fun _ => 0) u v ≤ chiralC3 u v := by
    intro u v
    have h := shortestDiss_le_walkDiss (by omega : 0 < 3) chiralC3 (fun _ => 0) h0 1
      (fun i => if i.val = 0 then u else v)
    simpa [walkDiss, edgeDiss] using h
  have hcw_eq_ccw :
      shortestDiss chiralC3 (fun _ => 0) 0 1 + shortestDiss chiralC3 (fun _ => 0) 1 2 +
        shortestDiss chiralC3 (fun _ => 0) 2 0 =
      shortestDiss chiralC3 (fun _ => 0) 1 0 + shortestDiss chiralC3 (fun _ => 0) 2 1 +
        shortestDiss chiralC3 (fun _ => 0) 0 2 := by
    have g01 := shortestDiss_gauge_shift_law (by omega : 0 < 3) chiralC3 (fun _ => 0) φ h0 hφ 0 1
    have g12 := shortestDiss_gauge_shift_law (by omega : 0 < 3) chiralC3 (fun _ => 0) φ h0 hφ 1 2
    have g20 := shortestDiss_gauge_shift_law (by omega : 0 < 3) chiralC3 (fun _ => 0) φ h0 hφ 2 0
    have g10 := shortestDiss_gauge_shift_law (by omega : 0 < 3) chiralC3 (fun _ => 0) φ h0 hφ 1 0
    have g21 := shortestDiss_gauge_shift_law (by omega : 0 < 3) chiralC3 (fun _ => 0) φ h0 hφ 2 1
    have g02 := shortestDiss_gauge_shift_law (by omega : 0 < 3) chiralC3 (fun _ => 0) φ h0 hφ 0 2
    have s01 := hsym 0 1
    have s12 := hsym 1 2
    have s20 := hsym 2 0
    linarith
  have hcw_le :
      shortestDiss chiralC3 (fun _ => 0) 0 1 + shortestDiss chiralC3 (fun _ => 0) 1 2 +
        shortestDiss chiralC3 (fun _ => 0) 2 0 ≤ 3 := by
    have a : shortestDiss chiralC3 (fun _ => 0) 0 1 ≤ 1 := by
      have h := h1step 0 1; norm_num [chiralC3] at h; exact h
    have b : shortestDiss chiralC3 (fun _ => 0) 1 2 ≤ 1 := by
      have h := h1step 1 2; norm_num [chiralC3] at h; exact h
    have c : shortestDiss chiralC3 (fun _ => 0) 2 0 ≤ 1 := by
      have h := h1step 2 0; norm_num [chiralC3] at h; exact h
    linarith
  have hwalk_ne_ge1 : ∀ (k : ℕ) (p : Fin (k + 1) → Fin 3),
      p 0 ≠ p (Fin.last k) → 1 ≤ walkCost (edgeDiss chiralC3 (fun _ => 0)) p := by
    intro k
    induction k with
    | zero => intro p hne; exact absurd rfl hne
    | succ k ih =>
      intro p hne
      let p_tail : Fin (k + 1) → Fin 3 := fun i => p i.succ
      have hsplit : walkCost (edgeDiss chiralC3 (fun _ => 0)) p =
          edgeDiss chiralC3 (fun _ => 0) (p 0) (p ⟨1, by omega⟩) +
          walkCost (edgeDiss chiralC3 (fun _ => 0)) p_tail := by
        unfold walkCost; rw [Fin.sum_univ_succ]; rfl
      have htail_nonneg : 0 ≤ walkCost (edgeDiss chiralC3 (fun _ => 0)) p_tail := by
        unfold walkCost; exact Finset.sum_nonneg fun i _ => h0 _ _
      by_cases hstep : p 0 = p ⟨1, by omega⟩
      · have hne_tail : p_tail 0 ≠ p_tail (Fin.last k) := by
          change p ⟨1, by omega⟩ ≠ p (Fin.last (k + 1))
          rw [← hstep]; exact hne
        have h1 := ih p_tail hne_tail
        have h2 := h0 (p 0) (p ⟨1, by omega⟩)
        linarith
      · have h1 := chiralC3_ne_ge_one (p 0) (p ⟨1, by omega⟩) hstep
        linarith
  have hccw_ge : ∀ u v : Fin 3,
      ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2)) →
      2 ≤ shortestDiss chiralC3 (fun _ => 0) u v := by
    intro u v huv
    obtain ⟨m, w, _, hw0, hwlast, hcost⟩ := spPos_attained (edgeDiss chiralC3 (fun _ => 0)) 3 u v
    rw [shortestDiss, ← hcost]
    have hind : ∀ (k : ℕ) (p : Fin (k + 1) → Fin 3),
        p 0 = u → p (Fin.last k) = v →
        2 ≤ walkCost (edgeDiss chiralC3 (fun _ => 0)) p := by
      intro k
      induction k with
      | zero =>
        intro p hp0 hplast
        have heq : u = v := hp0.symm.trans hplast
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd heq (by decide)
      | succ k ih =>
        intro p hp0 hplast
        let p_tail : Fin (k + 1) → Fin 3 := fun i => p i.succ
        have hsplit : walkCost (edgeDiss chiralC3 (fun _ => 0)) p =
            edgeDiss chiralC3 (fun _ => 0) (p 0) (p ⟨1, by omega⟩) +
            walkCost (edgeDiss chiralC3 (fun _ => 0)) p_tail := by
          unfold walkCost; rw [Fin.sum_univ_succ]; rfl
        have htail_nonneg : 0 ≤ walkCost (edgeDiss chiralC3 (fun _ => 0)) p_tail := by
          unfold walkCost; exact Finset.sum_nonneg fun i _ => h0 _ _
        by_cases h1 : p ⟨1, by omega⟩ = u
        · have hge := ih p_tail h1 (by simpa [p_tail] using hplast)
          have hfirst := h0 (p 0) (p ⟨1, by omega⟩)
          linarith
        · by_cases h2 : p ⟨1, by omega⟩ = v
          · have hfirst : 2 ≤ edgeDiss chiralC3 (fun _ => 0) (p 0) (p ⟨1, by omega⟩) := by
              rw [hp0, h2]; exact chiralC3_ccw_ge_two u v huv
            linarith
          · have hfirst := chiralC3_ne_ge_one (p 0) (p ⟨1, by omega⟩) (by rw [hp0]; exact Ne.symm h1)
            have htail_ge1 := hwalk_ne_ge1 k p_tail (by
              change p ⟨1, by omega⟩ ≠ p (Fin.last (k + 1))
              rw [hplast]; exact h2)
            linarith
    exact hind m w hw0 hwlast
  have c1 := hccw_ge 1 0 (Or.inl ⟨rfl, rfl⟩)
  have c2 := hccw_ge 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have c3 := hccw_ge 0 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  linarith

end Relic.Book1TopologyMetricModern
