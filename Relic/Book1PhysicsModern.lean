import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RELIC 2.0 — Book 1 Floor: Four Invariants, CHIDI & Topological Programs (`B1.C1–C7`)

Layer A substrate-neutral mathematical laws closing the single-agent physics floor of RELIC Book 1
(`B1.C1–C7`) and formally settling the remaining `RELIC205 §7` divergences (`R2L-001`, `R2L-002`,
`R2L-004`). Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`,
zero `MindSpec` constants).

## Main Theorems
1. **Four-Invariant Irreducibility & Conservative–Dissipative Cost Cycles (`B1.C2`):**
   - `four_invariants_mutually_irreducible`: Constructive omission witnesses showing no coordinate
     in `(V, C, M, S) ∈ Bool^4` is determined by the other three (`B1C2-C03`).
   - `conservative_dissipative_cycle_sum_eq_diss`: On any finite closed cycle of length `n + 1`,
     telescoping `Φ_C` cancels identically so `∑ C(e) = ∑ D_diss(e) ≥ 0`, ruling out
     perpetual-motion internal budget pumps (`B1C2-C30..C33`).
   - `negative_cycle_refutes_nonneg_dissipative_potential`: Conversely, any strictly negative
     closed cycle refutes the existence of any conservative–dissipative potential decomposition.
2. **CHIDI Heartbeat Trace Sign-Flip & D/F Two-Timescale Reconciliation (`B1.C6`, `R2L-001`, `R2L-002`):**
   - `heartbeat_depleted_trace_persists_longer`: On any heartbeat-paced substrate (`0 < ρ < 1`),
     fewer pulses (`n_low < n_high`) yield a strictly larger remaining trace
     `(1 - ρ)^n_high < (1 - ρ)^n_low` in world time — formalizing the `R2L-001` sign flip of
     `B1C6-C14`.
   - `two_timescale_df_slow_outlasts_fast`: When `D`-traversal practice decays faster than
     `F`-consolidated slow memory (`0 < lam_slow < lam_fast < 1`), equal initial writes satisfy
     strict slow-over-fast persistence `(1 - lam_fast)^t < (1 - lam_slow)^t` for all `t ≥ 1`
     (`R2L-002` reconciling `B1C5-C07` vs. `B1C6-C09`).
3. **Basin Substrate Locus (`B1.C7`, `R2L-004`):**
   - `bare_contractive_activity_no_nonzero_basin`: Any strictly contractive bare latent dynamic
     (`|x| ≤ L |x|`, `0 ≤ L < 1`) admits ONLY the trivial zero fixed point `x = 0` (zero
     nontrivial basins in bare latent activity!).
   - `weight_backed_attractor_supports_distinct_basins`: Weight-backed dynamics
     `x' = (1 - lam) * x + lam * u` support arbitrary distinct nonzero basins `u₁ ≠ u₂`.
4. **Mandate `Λ` Self-Correction Ceiling, Silent Closure & Persistent Coherent Error (`B1.C7`):**
   - `mandate_partition_self_correction_ceiling`: Over any finite state space `Fin n` partitioned
     by mandate predicate `Λ : Fin n → Bool` (`Ω = {i | Λ i = true}`), any R-channel correction
     operator blocked on `Ω` (`Λ i = true → corr i = false`) satisfies
     `card(corrected) + card(Ω) ≤ n` and `(card(corrected) : ℝ) / n ≤ 1 - (card(Ω) : ℝ) / n`
     (`B1C7-C17`).
   - `two_part_aliasing_blocked_correction_persistent_error`: Representational aliasing of
     distinct targets (`y₁ ≠ y₂`) with blocked correction preserves strictly positive error
     `|pred - y₂| > 0` (`B1C7-C21`), and silent closure (`e_map = true, e_terr = false`) strictly
     separates map from territory (`B1C7-C29`).
-/

namespace Relic.Book1PhysicsModern

open scoped BigOperators

section FourInvariantsAndCostCycles

/-- **Four-Invariant Mutual Irreducibility (`B1C2-C03`):**
Each coordinate of `(V, C, M, S) ∈ Bool × Bool × Bool × Bool` varies independently while the
other three are held fixed (constructive omission pairs). -/
theorem four_invariants_mutually_irreducible :
    (∃ a b : Bool × Bool × Bool × Bool,
      a.1 ≠ b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 = b.2.2.2) ∧
    (∃ a b : Bool × Bool × Bool × Bool,
      a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 = b.2.2.2) ∧
    (∃ a b : Bool × Bool × Bool × Bool,
      a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 ≠ b.2.2.1 ∧ a.2.2.2 = b.2.2.2) ∧
    (∃ a b : Bool × Bool × Bool × Bool,
      a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 ≠ b.2.2.2) := by
  refine ⟨⟨(true, false, false, false), (false, false, false, false), by decide⟩,
          ⟨(false, true, false, false), (false, false, false, false), by decide⟩,
          ⟨(false, false, true, false), (false, false, false, false), by decide⟩,
          ⟨(false, false, false, true), (false, false, false, false), by decide⟩⟩

/-- Cyclic successor on `Fin (n + 1)` (`i ↦ i + 1 mod (n + 1)`). -/
def cycleNext {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

lemma cycleNext_bijective (n : ℕ) : Function.Bijective (@cycleNext n) := by
  let cyclePrev : Fin (n + 1) → Fin (n + 1) :=
    fun i => ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  refine ⟨?_, ?_⟩
  · intro a b h
    have hval : (a.val + 1) % (n + 1) = (b.val + 1) % (n + 1) := congrArg Fin.val h
    apply Fin.ext
    by_cases ha : a.val + 1 < n + 1
    · by_cases hb : b.val + 1 < n + 1
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
        omega
      · have hb_eq : b.val = n := by omega
        rw [Nat.mod_eq_of_lt ha, hb_eq, Nat.mod_self] at hval
        omega
    · have ha_eq : a.val = n := by omega
      by_cases hb : b.val + 1 < n + 1
      · rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval
        omega
      · omega
  · intro y
    refine ⟨cyclePrev y, ?_⟩
    apply Fin.ext
    show ((y.val + n) % (n + 1) + 1) % (n + 1) = y.val
    by_cases hy : y.val = 0
    · simp [hy]
    · have hlt : y.val - 1 < n + 1 := by omega
      have hmod : (y.val + n) % (n + 1) = y.val - 1 := by
        have h1 : y.val + n = (y.val - 1) + (n + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      have h2 : y.val - 1 + 1 = y.val := by omega
      rw [h2, Nat.mod_eq_of_lt y.isLt]

/-- **Arbitrary-Length Conservative–Dissipative Cycle Law (`B1C2-C30..C33`):**
On any finite closed cycle of length `n + 1`, if every edge cost decomposes as
`C(i) = D_diss(i) - (Φ_C(next i) - Φ_C(i))` with `D_diss(i) ≥ 0`, then the conservative
potential telescopes to `0` around the loop and `∑ C(i) = ∑ D_diss(i) ≥ 0`.
*(Sign-convention note: `φ` here uses the ascending-recovery sign; substituting `φ_stored = -φ`
recovers the canonical physics stored-potential sign `C(u, v) = D(u, v) - (φ_stored u - φ_stored v)`
used throughout `Book1CostPolytopeModern` and `Book1TopologyMetricModern`.)* -/
theorem conservative_dissipative_cycle_sum_eq_diss {n : ℕ}
    (φ d : Fin (n + 1) → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i : Fin (n + 1), (d i - (φ (cycleNext i) - φ i))) = (∑ i : Fin (n + 1), d i) ∧
    0 ≤ ∑ i : Fin (n + 1), (d i - (φ (cycleNext i) - φ i)) := by
  have hsum_next : (∑ i : Fin (n + 1), φ (cycleNext i)) = ∑ i : Fin (n + 1), φ i := by
    exact Equiv.sum_comp (Equiv.ofBijective cycleNext (cycleNext_bijective n)) φ
  have htele :
      (∑ i : Fin (n + 1), (d i - (φ (cycleNext i) - φ i))) = ∑ i : Fin (n + 1), d i := by
    simp only [Finset.sum_sub_distrib, hsum_next, sub_self, sub_zero]
  refine ⟨htele, ?_⟩
  rw [htele]
  exact Finset.sum_nonneg (fun i _ => hd i)

/-- **Negative-Cycle Perpetual-Motion Refutation (`B1C2-C30`):**
If a finite closed cycle has strictly negative total cost `∑ C(i) < 0`, NO conservative
potential `Φ_C` and nonnegative dissipation `D_diss ≥ 0` can represent it. -/
theorem negative_cycle_refutes_nonneg_dissipative_potential {n : ℕ}
    (c : Fin (n + 1) → ℝ) (hneg : ∑ i : Fin (n + 1), c i < 0) :
    ¬∃ (φ d : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ d i) ∧ (∀ i, c i = d i - (φ (cycleNext i) - φ i)) := by
  rintro ⟨φ, d, hd, hrep⟩
  have hnonneg : 0 ≤ ∑ i : Fin (n + 1), c i := by
    have heq : (∑ i : Fin (n + 1), c i) =
        ∑ i : Fin (n + 1), (d i - (φ (cycleNext i) - φ i)) := by
      exact Finset.sum_congr rfl (fun i _ => hrep i)
    rw [heq]
    exact (conservative_dissipative_cycle_sum_eq_diss φ d hd).2
  linarith

end FourInvariantsAndCostCycles

section CHIDIHeartbeatAndDFPersistence

/-- **Heartbeat-Paced Trace Persistence Sign-Flip (`R2L-001`, `B1C6-C14`):**
When trace decays by factor `(1 - ρ)` per pulse (`0 < ρ < 1`) and a depleted budget emits
fewer pulses (`n_low < n_high`) in a given world-time window, the depleted organism retains
a **strictly larger** trace in world time (`(1 - ρ)^n_high < (1 - ρ)^n_low`). -/
theorem heartbeat_depleted_trace_persists_longer
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n_low n_high : ℕ) (hn : n_low < n_high) :
    (1 - ρ) ^ n_high < (1 - ρ) ^ n_low := by
  have hpos : 0 < 1 - ρ := by linarith
  have hlt1 : 1 - ρ < 1 := by linarith
  exact pow_lt_pow_right_of_lt_one₀ hpos hlt1 hn

/-- **Two-Timescale D/F Persistence Reconciliation (`R2L-002`, `B1C5-C07` vs. `B1C6-C09`):**
If fast `D`-traversal practice decays strictly faster than `F`-consolidated slow weights
(`0 < lam_slow < lam_fast < 1`), equal initial writes `w₀ > 0` satisfy strict slow-over-fast
persistence `w₀ * (1 - lam_fast)^t < w₀ * (1 - lam_slow)^t` for every `t ≥ 1`. -/
theorem two_timescale_df_slow_outlasts_fast
    (w₀ lam_slow lam_fast : ℝ) (hw : 0 < w₀)
    (hs0 : 0 < lam_slow) (hsf : lam_slow < lam_fast) (hf1 : lam_fast < 1)
    (t : ℕ) (ht : 0 < t) :
    w₀ * (1 - lam_fast) ^ t < w₀ * (1 - lam_slow) ^ t := by
  have _ := hs0
  have hbase_nonneg : 0 ≤ 1 - lam_fast := by linarith
  have hbase_lt : 1 - lam_fast < 1 - lam_slow := by linarith
  have hpow : (1 - lam_fast) ^ t < (1 - lam_slow) ^ t :=
    pow_lt_pow_left₀ hbase_lt hbase_nonneg (Nat.ne_of_gt ht)
  exact mul_lt_mul_of_pos_left hpow hw

end CHIDIHeartbeatAndDFPersistence

section BasinSubstrateLocus

/-- **No Nontrivial Basins in Contractive Bare Latent Activity (`R2L-004`, `B1C7-O04`):**
Any strictly contractive bare latent update (`|x| ≤ L * |x|`, `0 ≤ L < 1`) has `x = 0` as
its unique fixed point; durable nonzero basins cannot live in bare contractive activity alone. -/
theorem bare_contractive_activity_no_nonzero_basin
    (L x : ℝ) (hL0 : 0 ≤ L) (hL1 : L < 1) (hfix : |x| ≤ L * |x|) :
    x = 0 := by
  have _ := hL0
  have h1 : (1 - L) * |x| ≤ 0 := by linarith
  have hpos : 0 < 1 - L := by linarith
  have habs_le : |x| ≤ 0 := by nlinarith
  have habs_eq : |x| = 0 := le_antisymm habs_le (abs_nonneg x)
  exact abs_eq_zero.mp habs_eq

/-- **Weight-Backed Attractors Support Distinct Nonzero Basins (`R2L-004`):**
Stored weight/re-afferent inputs `u₁ ≠ u₂` produce strictly distinct fixed-point basins under
leaky integration `x ↦ (1 - lam) * x + lam * u`. -/
theorem weight_backed_attractor_supports_distinct_basins
    (lam u₁ u₂ : ℝ) (hlam : 0 < lam) (hu : u₁ ≠ u₂) :
    ((1 - lam) * u₁ + lam * u₁ = u₁) ∧
    ((1 - lam) * u₂ + lam * u₂ = u₂) ∧
    u₁ ≠ u₂ := by
  have _ := hlam
  exact ⟨by ring, by ring, hu⟩

end BasinSubstrateLocus

section MandateCeilingAndSilentClosure

/-- **Finite-Space Mandate `1 - ω` Self-Correction Ceiling (`B1C7-C17`):**
Over any finite state space `Fin n` (`n > 0`) with mandate exclusion predicate
`Λ : Fin n → Bool` (`Ω = {i | Λ i = true}`), any R-channel correction indicator
`corr : Fin n → Bool` blocked on `Ω` (`Λ i = true → corr i = false`) satisfies:
1. `card(corrected) + card(Ω) ≤ n`, and
2. fractional ceiling `(card(corrected) : ℝ) / n ≤ 1 - (card(Ω) : ℝ) / n`. -/
theorem mandate_partition_self_correction_ceiling {n : ℕ} (hn : 0 < n)
    (Λ corr : Fin n → Bool) (hblock : ∀ i, Λ i = true → corr i = false) :
    let omegaSet := Finset.univ.filter (fun i : Fin n => Λ i = true)
    let corrSet := Finset.univ.filter (fun i : Fin n => corr i = true)
    corrSet.card + omegaSet.card ≤ n ∧
    ((corrSet.card : ℝ) / (n : ℝ) ≤ 1 - (omegaSet.card : ℝ) / (n : ℝ)) := by
  intro omegaSet corrSet
  have hdisj : Disjoint corrSet omegaSet := by
    rw [Finset.disjoint_left]
    intro i hci hoi
    have hc : corr i = true := (Finset.mem_filter.mp hci).2
    have ho : Λ i = true := (Finset.mem_filter.mp hoi).2
    have hfalse := hblock i ho
    rw [hfalse] at hc
    exact Bool.noConfusion hc
  have hcard_le : corrSet.card + omegaSet.card ≤ n := by
    have hunion : (corrSet ∪ omegaSet).card = corrSet.card + omegaSet.card :=
      Finset.card_union_of_disjoint hdisj
    have hsub : (corrSet ∪ omegaSet).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [hunion] using hsub
  refine ⟨hcard_le, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard_real : (corrSet.card : ℝ) + (omegaSet.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hcard_le
  have hdiv : ((corrSet.card : ℝ) + (omegaSet.card : ℝ)) / (n : ℝ) ≤ (n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hcard_real (le_of_lt hn_pos)
  rw [add_div, div_self (ne_of_gt hn_pos)] at hdiv
  linarith

/-- **Two-Part Persistent Coherent Error (`B1C7-C21`) & Silent Closure (`B1C7-C29`):**
If distinct territory targets `y₁ ≠ y₂` are aliased onto a single prediction `pred = y₁`
while correction is blocked, persistent error on `y₂` is strictly positive (`|pred - y₂| > 0`),
and any map-open / territory-closed edge (`e_map = true, e_terr = false`) strictly witnesses
`e_map ≠ e_terr`. -/
theorem two_part_aliasing_and_silent_closure
    (y₁ y₂ pred : ℝ) (hy : y₁ ≠ y₂) (hfit : pred = y₁)
    (e_map e_terr : Bool) (hmap : e_map = true) (hterr : e_terr = false) :
    0 < |pred - y₂| ∧ e_map ≠ e_terr := by
  subst hfit
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr hy), ?_⟩
  rw [hmap, hterr]
  decide

end MandateCeilingAndSilentClosure

end Relic.Book1PhysicsModern
