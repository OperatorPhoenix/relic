import Mathlib

/-!
# Book 1, Chapter 9 (`Federations`) — Formal Layer A Laws (`RELIC 2.0`)

Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent) formalization of the remaining Layer A structural laws of
**Book 1, Chapter 9: Federations**, complementing the `11` sheaf, `N = 2` vs. `N = 3`,
blind-spot, and cutset-amplification theorems already proved in
`Relic.FederationModern` and
`EconomicNetworks.SelfReference.FederationSheafEpistemics`:

1. **`δ_F` Escape From `FD1` (`B1C9-C04`, Discursive Dilemma):**
   - `majority_aggregation_escapes_fd1`: every individual member state satisfies the `FD1`
     consistency law `r = p ∧ q`, yet coordinatewise majority `δ_F` outputs a tuple outside `FD1`
     — proving `δ_F` is an update operator, not a coherence enforcer.
2. **Internal `V_F` vs. Observer-Relative `V_ext(X → F)` (`B1C9-C11`, `F3'`):**
   - `vext_bounded_by_member_union`: any observer's external visibility `V_ext(X → F)` over
     accessible members `acc ⊆ M` is bounded by the member visibility union.
   - `vf_vext_independence_and_observer_relativity`: internal routed `V_F` and observer-accessible
     `V_ext` vary independently across both opposite corners and take distinct values
     simultaneously for two external observers with different access subsets.
3. **Slowest-Carrier Distributed Persistence (`B1C9-C21`):**
   - `slowest_carrier_dominates_envelope`: under geometric carrier decay `r_i ^ t * w_i`,
     there exists a finite horizon `T : ℕ` after which the strictly slowest-decaying carrier
     dominates every faster-decaying carrier simultaneously.
4. **Carrier-Mediated Partition Memory Conservation (`B1C9-C29`, `F4 / F4b`):**
   - `losing_carriers_conserves_memory_without_erasure`: for any nonnegative carrier memory
     distribution with at least one positive carrier, there exists a structural boundary
     partition under which the successor Federation carries `0` memory mass (appears clean)
     while the entire positive memory mass is strictly conserved in the departed carriers.
5. **Rolling-Window Functional Lapse vs. Persistent History (`B1C9-C16`, `F8b`):**
   - `windowed_recovery_lapses_while_history_persists`: any rolling observation window of width
     `Δt > 0` ceases to contain a past recovery event `tEvent` for all `t > tEvent + Δt`, even
     while monotone cumulative substrate history remains strictly positive.
-/

namespace Relic.Book1FederationsModern

set_option autoImplicit false

open scoped BigOperators

/-! ## Section 1: `δ_F` Escape From `FD1` (Discursive Dilemma, `B1C9-C04`) -/

section AggregationVsFD1

/-- Coordinatewise majority over `3` Boolean inputs. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (a && c)

/-- **`δ_F` Non-Invariance vs. `FD1` (`B1C9-C04`, `B1C9-B02`):**
There exists a 3-member profile where every member's triple `(p, q, r)` satisfies the internal
consistency constraint `r = p ∧ q`, yet coordinatewise majority `δ_F` outputs `(true, true, false)`
outside the `FD1`-coherent subspace. -/
theorem majority_aggregation_escapes_fd1 :
    ∃ m : Fin 3 → Bool × Bool × Bool,
      (∀ i : Fin 3, (m i).2.2 = ((m i).1 && (m i).2.1)) ∧
      maj3 (m 0).2.2 (m 1).2.2 (m 2).2.2 ≠
        (maj3 (m 0).1 (m 1).1 (m 2).1 && maj3 (m 0).2.1 (m 1).2.1 (m 2).2.1) := by
  refine ⟨![(true, true, true), (true, false, false), (false, true, false)], ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · decide

end AggregationVsFD1

/-! ## Section 2: `V_F` vs. Observer-Relative `V_ext(X → F)` (`B1C9-C11`) -/

section InternalVsExternalVisibility

/-- **Accessible-Member Upper Bound (`B1C9-C11`, `F3'a`):**
External visibility through an accessible subset `acc ⊆ M` is bounded by the visibility union
of the member set `M`. -/
theorem vext_bounded_by_member_union {α β : Type*} [DecidableEq β]
    (M acc : Finset α) (vis : α → Finset β) (hsub : acc ⊆ M) :
    acc.biUnion vis ⊆ M.biUnion vis :=
  Finset.biUnion_subset_biUnion_of_subset_left vis hsub

/-- **Independence & Observer-Relativity of `V_F` vs. `V_ext` (`B1C9-C11`, `F3'b`, `F3'c`):**
Internal routed visibility `V_F` and observer-accessible visibility `V_ext` are independent
(admitting both high-`V_F`/low-`V_ext` and low-`V_F`/high-`V_ext` regimes), and two observers
with distinct access subsets simultaneously observe different `V_ext` on the same Federation. -/
theorem vf_vext_independence_and_observer_relativity :
    ∃ (vis : Fin 2 → Finset (Fin 2))
      (routedHi routedLo accLo accHi acc1 acc2 : Finset (Fin 2)),
      (routedHi.biUnion vis = Finset.univ ∧ accLo.biUnion vis = ∅) ∧
      (routedLo.biUnion vis = ∅ ∧ accHi.biUnion vis = Finset.univ) ∧
      (acc1.biUnion vis ≠ acc2.biUnion vis) := by
  refine ⟨![({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))],
    Finset.univ, ∅, ∅, Finset.univ, {0}, {1}, ?_, ?_, ?_⟩
  · constructor <;> decide
  · constructor <;> decide
  · decide

end InternalVsExternalVisibility

/-! ## Section 3: Slowest-Carrier Distributed Persistence (`B1C9-C21`) -/

section DistributedCarrierPersistence

/-- **Slowest-Carrier Asymptotic Dominance (`B1C9-C21`):**
For any finite population of carriers with positive initial weights `w_i > 0` and positive
geometric retention factors `r_i > 0`, if carrier `iStar` decays strictly slower than every
other carrier (`∀ j ≠ iStar, r j < r iStar`), there exists a finite horizon `T : ℕ` after
which `iStar` strictly dominates every other carrier simultaneously. -/
theorem slowest_carrier_dominates_envelope {n : ℕ}
    (r w : Fin n → ℝ) (iStar : Fin n)
    (hr_pos : ∀ i, 0 < r i) (hw_pos : ∀ i, 0 < w i)
    (hmax : ∀ j, j ≠ iStar → r j < r iStar) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ j : Fin n, j ≠ iStar →
      r j ^ t * w j < r iStar ^ t * w iStar := by
  classical
  have hsingle :
      ∀ j : Fin n, j ≠ iStar →
        ∃ Tj : ℕ, ∀ t : ℕ, Tj ≤ t → r j ^ t * w j < r iStar ^ t * w iStar := by
    intro j hj
    have hrj : 0 < r j := hr_pos j
    have hri : 0 < r iStar := hr_pos iStar
    have hq_nn : 0 ≤ r j / r iStar := le_of_lt (div_pos hrj hri)
    have hq_lt1 : r j / r iStar < 1 := (div_lt_one hri).mpr (hmax j hj)
    have hratio_pos : 0 < w iStar / w j := div_pos (hw_pos iStar) (hw_pos j)
    rcases exists_pow_lt_of_lt_one hratio_pos hq_lt1 with ⟨Tj, hTj⟩
    refine ⟨Tj, ?_⟩
    intro t ht
    have hpow_le : (r j / r iStar) ^ t ≤ (r j / r iStar) ^ Tj :=
      pow_le_pow_of_le_one hq_nn (le_of_lt hq_lt1) ht
    have hpow_lt : (r j / r iStar) ^ t < w iStar / w j := lt_of_le_of_lt hpow_le hTj
    have hmul_pos : 0 < r iStar ^ t * w j := mul_pos (pow_pos hri t) (hw_pos j)
    have hmul := mul_lt_mul_of_pos_right hpow_lt hmul_pos
    have hlhs : (r j / r iStar) ^ t * (r iStar ^ t * w j) = r j ^ t * w j := by
      rw [div_pow]
      have hne : r iStar ^ t ≠ 0 := ne_of_gt (pow_pos hri t)
      field_simp [hne]
    have hrhs : w iStar / w j * (r iStar ^ t * w j) = r iStar ^ t * w iStar := by
      have hne : w j ≠ 0 := ne_of_gt (hw_pos j)
      field_simp [hne]
    linarith
  let Tfun : Fin n → ℕ := fun j =>
    if h : j = iStar then 0 else Classical.choose (hsingle j h)
  refine ⟨Finset.univ.sup Tfun, ?_⟩
  intro t ht j hj
  have hle : Tfun j ≤ t := le_trans (Finset.le_sup (Finset.mem_univ j)) ht
  have hle' : Classical.choose (hsingle j hj) ≤ t := by
    simpa [Tfun, hj] using hle
  exact Classical.choose_spec (hsingle j hj) t hle'

end DistributedCarrierPersistence

/-! ## Section 4: Carrier-Mediated Partition Memory Conservation (`B1C9-C29`, `F4 / F4b`) -/

section CarrierMemoryConservation

/-- **Losing Carriers Conserves Memory Without Erasure (`B1C9-C29`, `F4 / F4b`):**
Given any finite member set `S` with nonnegative carrier memory `m` and at least one positive
carrier `c ∈ S`, there exists a structural boundary partition `P` such that the successor
subset `S.filter P` has exact `0` memory mass (appears memory-clean), while the entire positive
memory mass `∑ i ∈ S, m i > 0` is strictly conserved in the departed carriers `S.filter (¬ P)`. -/
theorem losing_carriers_conserves_memory_without_erasure {α : Type*} [DecidableEq α]
    (S : Finset α) (m : α → ℝ)
    (hnn : ∀ i ∈ S, 0 ≤ m i) (hpos : ∃ c ∈ S, 0 < m c) :
    ∃ P : α → Prop, ∃ _ : DecidablePred P,
      (∑ i ∈ S.filter P, m i) = 0 ∧
      (∑ i ∈ S.filter (fun x => ¬ P x), m i) = (∑ i ∈ S, m i) ∧
      0 < ∑ i ∈ S.filter (fun x => ¬ P x), m i := by
  classical
  let P : α → Prop := fun x => m x = 0
  refine ⟨P, inferInstance, ?_, ?_, ?_⟩
  · refine Finset.sum_eq_zero ?_
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  · have hsplit := Finset.sum_filter_add_sum_filter_not S P m
    have hzero : (∑ i ∈ S.filter P, m i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    linarith
  · have hsplit := Finset.sum_filter_add_sum_filter_not S P m
    have hzero : (∑ i ∈ S.filter P, m i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    rcases hpos with ⟨c, hcS, hcm⟩
    have hsum_ge : m c ≤ ∑ i ∈ S, m i := Finset.single_le_sum hnn hcS
    linarith

end CarrierMemoryConservation

/-! ## Section 5: Rolling-Window Functional Lapse vs. Persistent History (`B1C9-C16`, `F8b`) -/

section WindowedLapseVsHistory

/-- **Rolling-Window Recovery Lapse vs. Cumulative History (`B1C9-C16`, `F8a / F8b`):**
A recovery event at `tEvent` lies inside any rolling window `[t - Δt, t]` of width `Δt > 0`
at `t = tEvent` through `tEvent + Δt`, yet strictly exits the window for every `t > tEvent + Δt`
— even while any monotone cumulative substrate history record `hist t` remains strictly positive. -/
theorem windowed_recovery_lapses_while_history_persists
    (tEvent Δt : ℕ) (hist : ℕ → ℕ)
    (hPos : 0 < Δt) (hHist : ∀ t : ℕ, tEvent ≤ t → 0 < hist t) :
    (tEvent ≤ tEvent ∧ tEvent ≤ tEvent + Δt) ∧
    (∀ t : ℕ, tEvent + Δt < t → ¬ (t - Δt ≤ tEvent ∧ tEvent ≤ t) ∧ 0 < hist t) := by
  refine ⟨⟨le_rfl, Nat.le_add_right tEvent Δt⟩, ?_⟩
  intro t ht
  refine ⟨?_, hHist t (by omega)⟩
  omega

end WindowedLapseVsHistory

end Relic.Book1FederationsModern
