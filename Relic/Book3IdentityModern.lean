import Mathlib

/-!
# RELIC 2.0 — Book 3, Chapter 3 (`Identity Continuity, Branching, and Rupture`) — Formal Layer A Laws

Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent, zero `MindSpec` constants) formalization of **Branching Identity
Continuity vs. Lineage on Directed Causal Instantiation Graphs** `(V, E, τ)` for
**RELIC 2.0 Book 3, Chapter 3**:

1. `causal_dag_lineage_partial_order`: strict temporal causality (`∀ u v, E u v → τ u < τ v`)
   makes causal-DAG reachability (`Lineage E := Relation.ReflTransGen E`) a partial order
   (reflexive, transitive, antisymmetric) with zero intra-slice lineage between distinct instances.
2. `non_branching_chain_zero_coexistence`: on any strictly time-ordered causal graph satisfying
   `out_deg ≤ 1` (`∀ u v₁ v₂, E u v₁ → E u v₂ → v₁ = v₂`) and `in_deg ≤ 1`
   (`∀ u₁ u₂ v, E u₁ v → E u₂ v → u₁ = u₂`), undirected connected components are totally ordered
   by `Lineage E` and satisfy **zero simultaneous coexistence** across every time slice
   (`τ u = τ v → u = v`).
3. `destructive_reconstruction_separates_isomorphism_from_continuity`: destructive termination
   (`∀ w, ¬ E u₂ w`) paired with a later topologically identical copy (`τ u₂ < τ v₂`,
   `topo u₁ = topo u₂ ∧ topo v₁ = topo v₂`) collapses every state/topology-only classifier while
   strictly breaking causal continuity in both directions (`¬ Lineage E u₂ v₂ ∧ ¬ Lineage E v₂ u₂`),
   separating topological isomorphism from causal continuation.
4. `branching_split_coexistence_separates_identity_from_lineage`: defining `Identity E` as
   `Relation.ReflTransGen (NonBranchingStep E)`, `Identity E` strictly refines `Lineage E`, yet
   any branching split (`E r v₁ ∧ E r v₂`, `v₁ ≠ v₂`, `τ v₁ = τ v₂`) preserves `Lineage E r v₁`
   and `Lineage E r v₂` while strictly refuting `Identity E r v₁` and `Identity E r v₂` and
   leaving concurrent siblings causally incomparable (`¬ Lineage E v₁ v₂ ∧ ¬ Lineage E v₂ v₁`).
5. `branching_identity_equivalence_impossibility`: while undirected non-branching identity
   (`Relation.EqvGen (NonBranchingStep E)`) always enforces zero simultaneous coexistence across
   every time slice, the presence of ANY concurrent branching split makes it mathematically
   impossible for ANY equivalence relation `R` on `V` to simultaneously preserve every causal edge
   (`E x y → R x y`) and forbid simultaneous coexistence (`R x y → τ x = τ y → x = y`).
6. `gap_bridged_persistence_vs_destructive_break`: a dormant temporal gap (`τ u + 1 < τ v`, e.g.,
   sleep, coma, or paused instantiation) bridged by a single `NonBranchingStep E u v` provably
   leaves every intermediate time slice `τ u < t_gap < τ v` unoccupied by `u`'s entire identity
   chain while preserving `Identity E u v` and zero coexistence; by contrast, a fresh post-gap
   reconstruction (`∀ w, ¬ E w v'`) with identical timestamp and topology collapses every
   timestamp-plus-topology observer yet strictly breaks both `Lineage` and `Identity`.
-/

namespace Relic.Book3IdentityModern

set_option autoImplicit false

/-! ## Core Definitions: Lineage vs. Non-Branching Identity on Causal Instantiation Graphs -/

/-- Causal-DAG reachability preorder (`Lineage`): reflexive-transitive closure of causal edges `E`. -/
def Lineage {V : Type*} (E : V → V → Prop) : V → V → Prop :=
  Relation.ReflTransGen E

/-- A causal edge `E x y` is non-branching iff `y` is the unique causal successor of `x`
(`out_deg ≤ 1`) and `x` is the unique causal predecessor of `y` (`in_deg ≤ 1`). -/
def NonBranchingStep {V : Type*} (E : V → V → Prop) (x y : V) : Prop :=
  E x y ∧ (∀ y', E x y' → y' = y) ∧ (∀ x', E x' y → x' = x)

/-- Non-branching causal continuation (`Identity`): reflexive-transitive closure of
`NonBranchingStep E`. -/
def Identity {V : Type*} (E : V → V → Prop) : V → V → Prop :=
  Relation.ReflTransGen (NonBranchingStep E)

/-! ## Private Structural Lemmas -/

private lemma time_le_of_lineage {V : Type*} {E : V → V → Prop} {τ : V → ℕ}
    (hcausal : ∀ u v, E u v → τ u < τ v) {u v : V} (h : Lineage E u v) :
    τ u ≤ τ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (hcausal _ _ hstep))

private lemma time_lt_of_lineage_ne {V : Type*} {E : V → V → Prop} {τ : V → ℕ}
    (hcausal : ∀ u v, E u v → τ u < τ v) {u v : V} (h : Lineage E u v) (hne : u ≠ v) :
    τ u < τ v := by
  cases h with
  | refl => exact absurd rfl hne
  | tail hpre hstep =>
      exact lt_of_le_of_lt (time_le_of_lineage hcausal hpre) (hcausal _ _ hstep)

private lemma comparable_of_common_source {V : Type*} {E : V → V → Prop}
    (hout : ∀ u v₁ v₂, E u v₁ → E u v₂ → v₁ = v₂) {x y z : V}
    (hxy : Relation.ReflTransGen E x y) (hxz : Relation.ReflTransGen E x z) :
    Relation.ReflTransGen E y z ∨ Relation.ReflTransGen E z y := by
  induction hxy using Relation.ReflTransGen.head_induction_on generalizing z with
  | refl => exact Or.inl hxz
  | head hstep hrest ih =>
      rcases Relation.ReflTransGen.cases_head hxz with rfl | ⟨w, hstep', hrest'⟩
      · exact Or.inr (Relation.ReflTransGen.head hstep hrest)
      · have heq := hout _ _ _ hstep hstep'
        subst heq
        exact ih hrest'

private lemma comparable_of_common_target {V : Type*} {E : V → V → Prop}
    (hin : ∀ u₁ u₂ v, E u₁ v → E u₂ v → u₁ = u₂) {x y z : V}
    (hxz : Relation.ReflTransGen E x z) (hyz : Relation.ReflTransGen E y z) :
    Relation.ReflTransGen E x y ∨ Relation.ReflTransGen E y x := by
  induction hxz generalizing y with
  | refl => exact Or.inr hyz
  | tail hpre hstep ih =>
      cases hyz with
      | refl => exact Or.inl (Relation.ReflTransGen.tail hpre hstep)
      | tail hpre' hstep' =>
          have heq := hin _ _ _ hstep hstep'
          subst heq
          exact ih hpre'

private lemma nonBranchingStep_out_unique {V : Type*} {E : V → V → Prop}
    {u v₁ v₂ : V} (h1 : NonBranchingStep E u v₁) (h2 : NonBranchingStep E u v₂) :
    v₁ = v₂ :=
  (h1.2.1 v₂ h2.1).symm

private lemma nonBranchingStep_in_unique {V : Type*} {E : V → V → Prop}
    {u₁ u₂ v : V} (h1 : NonBranchingStep E u₁ v) (h2 : NonBranchingStep E u₂ v) :
    u₁ = u₂ :=
  (h1.2.2 u₂ h2.1).symm

private lemma identity_imp_lineage {V : Type*} {E : V → V → Prop} {u v : V}
    (h : Identity E u v) : Lineage E u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep.1

/-! ## Main Layer A Theorems (Book 3, Chapter 3) -/

/-- **Theorem 1 — Causal-DAG Lineage Partial Order & Zero Intra-Slice Lineage:**
On any strictly time-ordered causal instantiation graph (`E u v → τ u < τ v`), `Lineage E` is
reflexive, transitive, and antisymmetric, and no two distinct instances at the same time slice
can stand in a lineage relation in either direction. -/
theorem causal_dag_lineage_partial_order {V : Type*}
    (E : V → V → Prop) (τ : V → ℕ)
    (hcausal : ∀ u v, E u v → τ u < τ v) :
    (∀ u, Lineage E u u) ∧
    (∀ u v w, Lineage E u v → Lineage E v w → Lineage E u w) ∧
    (∀ u v, Lineage E u v → Lineage E v u → u = v) ∧
    (∀ u v, u ≠ v → τ u = τ v → ¬ Lineage E u v ∧ ¬ Lineage E v u) := by
  refine ⟨fun _ => Relation.ReflTransGen.refl,
          fun _ _ _ h1 h2 => h1.trans h2,
          ?_, ?_⟩
  · intro u v huv hvu
    by_contra hne
    have h1 : τ u < τ v := time_lt_of_lineage_ne hcausal huv hne
    have h2 : τ v < τ u := time_lt_of_lineage_ne hcausal hvu (Ne.symm hne)
    omega
  · intro u v hne hτ
    refine ⟨fun huv => ?_, fun hvu => ?_⟩
    · have := time_lt_of_lineage_ne hcausal huv hne
      omega
    · have := time_lt_of_lineage_ne hcausal hvu (Ne.symm hne)
      omega

/-- **Theorem 2 — Unbroken Non-Branching Causal Chain Guarantees Zero Simultaneous Coexistence:**
If a strictly time-ordered causal instantiation graph satisfies `out_deg ≤ 1` (`hout`) and
`in_deg ≤ 1` (`hin`), then:
1. Any two vertices in the same undirected connected component (`Relation.EqvGen E u v`) are
   causally comparable (`Lineage E u v ∨ Lineage E v u`);
2. Zero simultaneous coexistence holds across EVERY time slice (`Relation.EqvGen E u v →
   τ u = τ v → u = v`). -/
theorem non_branching_chain_zero_coexistence {V : Type*}
    (E : V → V → Prop) (τ : V → ℕ)
    (hcausal : ∀ u v, E u v → τ u < τ v)
    (hout : ∀ u v₁ v₂, E u v₁ → E u v₂ → v₁ = v₂)
    (hin : ∀ u₁ u₂ v, E u₁ v → E u₂ v → u₁ = u₂) :
    (∀ u v, Relation.EqvGen E u v → Lineage E u v ∨ Lineage E v u) ∧
    (∀ u v, Relation.EqvGen E u v → τ u = τ v → u = v) := by
  have hcomp : ∀ u v, Relation.EqvGen E u v → Lineage E u v ∨ Lineage E v u := by
    intro u v h
    induction h with
    | rel _ _ hstep => exact Or.inl (Relation.ReflTransGen.single hstep)
    | refl _ => exact Or.inl Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact comparable_of_common_target hin h1 h2
        · exact comparable_of_common_source hout h1 h2
        · exact Or.inr (h2.trans h1)
  refine ⟨hcomp, ?_⟩
  intro u v heqv hτ
  by_contra hne
  rcases hcomp u v heqv with huv | hvu
  · have := time_lt_of_lineage_ne hcausal huv hne
    omega
  · have := time_lt_of_lineage_ne hcausal hvu (Ne.symm hne)
    omega

/-- **Theorem 3 — Destructive Reconstruction Separates Topological Isomorphism from Causal Continuity:**
When continuous continuation `(u₁, v₁)` (`E u₁ v₁`) and destructive reconstruction `(u₂, v₂)`
(`∀ w, ¬ E u₂ w`, `τ u₂ < τ v₂`) share identical endpoint internal topologies
(`topo u₁ = topo u₂ ∧ topo v₁ = topo v₂`), every topology-only classifier collapses identically
while causal lineage holds for `(u₁, v₁)` and fails in BOTH directions for `(u₂, v₂)`. -/
theorem destructive_reconstruction_separates_isomorphism_from_continuity {V Topo : Type*}
    (E : V → V → Prop) (τ : V → ℕ) (topo : V → Topo)
    (hcausal : ∀ u v, E u v → τ u < τ v)
    (u₁ v₁ u₂ v₂ : V)
    (hcont : E u₁ v₁)
    (hterm : ∀ w, ¬ E u₂ w)
    (hτ : τ u₂ < τ v₂)
    (hiso : topo u₁ = topo u₂ ∧ topo v₁ = topo v₂) :
    (∀ judge : Topo × Topo → Bool, judge (topo u₁, topo v₁) = judge (topo u₂, topo v₂)) ∧
    Lineage E u₁ v₁ ∧
    ¬ Lineage E u₂ v₂ ∧
    ¬ Lineage E v₂ u₂ := by
  refine ⟨fun judge => by rw [hiso.1, hiso.2], Relation.ReflTransGen.single hcont, ?_, ?_⟩
  · intro hlin
    rcases Relation.ReflTransGen.cases_head hlin with heq | ⟨w, hstep, _⟩
    · subst heq
      omega
    · exact hterm w hstep
  · intro hrev
    have hle := time_le_of_lineage hcausal hrev
    omega

/-- **Theorem 4 — Branching Split Coexistence Separates Identity from Lineage:**
On any strictly time-ordered causal graph, `Identity E` refines `Lineage E`. Whenever a vertex `r`
undergoes a branching split (`E r v₁ ∧ E r v₂`, `v₁ ≠ v₂`) into concurrent active time slices
(`τ v₁ = τ v₂`), both branches remain in `r`'s `Lineage`, NEITHER stands in `Identity` with `r`,
and the concurrent siblings are strictly incomparable in `Lineage`. -/
theorem branching_split_coexistence_separates_identity_from_lineage {V : Type*}
    (E : V → V → Prop) (τ : V → ℕ)
    (hcausal : ∀ u v, E u v → τ u < τ v)
    (r v₁ v₂ : V) (h1 : E r v₁) (h2 : E r v₂) (hne : v₁ ≠ v₂) (hconc : τ v₁ = τ v₂) :
    (∀ u v, Identity E u v → Lineage E u v) ∧
    (Lineage E r v₁ ∧ Lineage E r v₂) ∧
    (¬ Identity E r v₁ ∧ ¬ Identity E r v₂) ∧
    (¬ Lineage E v₁ v₂ ∧ ¬ Lineage E v₂ v₁) := by
  refine ⟨?_, ⟨Relation.ReflTransGen.single h1, Relation.ReflTransGen.single h2⟩, ⟨?_, ?_⟩, ?_⟩
  · intro u v hid
    exact identity_imp_lineage hid
  · intro hid1
    rcases Relation.ReflTransGen.cases_head hid1 with rfl | ⟨w, hnb, _⟩
    · have := hcausal _ _ h1
      omega
    · have hw1 : v₁ = w := hnb.2.1 v₁ h1
      have hw2 : v₂ = w := hnb.2.1 v₂ h2
      exact hne (hw1.trans hw2.symm)
  · intro hid2
    rcases Relation.ReflTransGen.cases_head hid2 with rfl | ⟨w, hnb, _⟩
    · have := hcausal _ _ h2
      omega
    · have hw1 : v₁ = w := hnb.2.1 v₁ h1
      have hw2 : v₂ = w := hnb.2.1 v₂ h2
      exact hne (hw1.trans hw2.symm)
  · exact (causal_dag_lineage_partial_order E τ hcausal).2.2.2 v₁ v₂ hne hconc

/-- **Theorem 5 — Branching Identity Equivalence Impossibility:**
1. Undirected non-branching identity (`Relation.EqvGen (NonBranchingStep E)`) unconditionally
   forbids simultaneous coexistence across every time slice (`τ u = τ v → u = v`);
2. Conversely, in the presence of ANY concurrent branching split
   (`E r v₁ ∧ E r v₂ ∧ v₁ ≠ v₂ ∧ τ v₁ = τ v₂`), NO equivalence relation `R : V → V → Prop` can
   simultaneously preserve every causal edge (`∀ x y, E x y → R x y`) and enforce zero
   simultaneous coexistence (`∀ x y, R x y → τ x = τ y → x = y`). -/
theorem branching_identity_equivalence_impossibility {V : Type*}
    (E : V → V → Prop) (τ : V → ℕ)
    (hcausal : ∀ u v, E u v → τ u < τ v) :
    (∀ u v, Relation.EqvGen (NonBranchingStep E) u v → τ u = τ v → u = v) ∧
    ((∃ r v₁ v₂, E r v₁ ∧ E r v₂ ∧ v₁ ≠ v₂ ∧ τ v₁ = τ v₂) →
      ¬ ∃ R : V → V → Prop,
        Equivalence R ∧
        (∀ x y, E x y → R x y) ∧
        (∀ x y, R x y → τ x = τ y → x = y)) := by
  refine ⟨?_, ?_⟩
  · exact (non_branching_chain_zero_coexistence (NonBranchingStep E) τ
      (fun _ _ h => hcausal _ _ h.1)
      (fun _ _ _ h1 h2 => nonBranchingStep_out_unique h1 h2)
      (fun _ _ _ h1 h2 => nonBranchingStep_in_unique h1 h2)).2
  · rintro ⟨r, v₁, v₂, h1, h2, hne, hconc⟩ ⟨R, hEqv, hpres, hcoex⟩
    have hr1 : R r v₁ := hpres r v₁ h1
    have hr2 : R r v₂ := hpres r v₂ h2
    have h12 : R v₁ v₂ := hEqv.trans (hEqv.symm hr1) hr2
    exact hne (hcoex v₁ v₂ h12 hconc)

/-- **Theorem 6 — Gap-Bridged Causal Persistence Preserves Identity Unlike Destructive Break:**
When a dormant temporal gap (`τ u + 1 < τ v`, e.g., sleep, coma, or paused substrate) is bridged
by a single `NonBranchingStep E u v`:
1. Every strictly intermediate time slice `τ u < t_gap < τ v` is provably unoccupied by `u`'s
   entire non-branching identity chain (`∀ w, Relation.EqvGen (NonBranchingStep E) u w → τ w ≠ t_gap`);
2. `Identity E u v` holds and zero simultaneous coexistence holds across `u`'s entire chain;
3. By contrast, a freshly initialized post-gap copy `v'` (`∀ w, ¬ E w v'`) sharing the exact
   same timestamp and internal topology (`τ v' = τ v ∧ topo v' = topo v`) collapses every
   timestamp-plus-topology classifier yet strictly fails both `Lineage E u v'` and `Identity E u v'`. -/
theorem gap_bridged_persistence_vs_destructive_break {V Topo : Type*}
    (E : V → V → Prop) (τ : V → ℕ) (topo : V → Topo)
    (hcausal : ∀ u v, E u v → τ u < τ v)
    (u v v' : V)
    (hgap : τ u + 1 < τ v)
    (hnb : NonBranchingStep E u v)
    (hfresh_v' : ∀ w, ¬ E w v')
    (hsame : τ v' = τ v ∧ topo v' = topo v) :
    (∀ t_gap : ℕ, τ u < t_gap → t_gap < τ v →
      ∀ w, Relation.EqvGen (NonBranchingStep E) u w → τ w ≠ t_gap) ∧
    Identity E u v ∧
    (∀ w₁ w₂, Relation.EqvGen (NonBranchingStep E) u w₁ →
      Relation.EqvGen (NonBranchingStep E) u w₂ → τ w₁ = τ w₂ → w₁ = w₂) ∧
    ¬ Lineage E u v' ∧
    ¬ Identity E u v' ∧
    (∀ judge : ℕ × Topo → Bool, judge (τ v, topo v) = judge (τ v', topo v')) := by
  have hnb_causal : ∀ x y, NonBranchingStep E x y → τ x < τ y := fun _ _ h => hcausal _ _ h.1
  have hchain := non_branching_chain_zero_coexistence (NonBranchingStep E) τ
    hnb_causal
    (fun _ _ _ h1 h2 => nonBranchingStep_out_unique h1 h2)
    (fun _ _ _ h1 h2 => nonBranchingStep_in_unique h1 h2)
  have hnot_lin : ¬ Lineage E u v' := by
    intro hlin
    cases hlin with
    | refl => omega
    | tail _ hstep => exact hfresh_v' _ hstep
  refine ⟨?_, Relation.ReflTransGen.single hnb, ?_, hnot_lin, ?_, ?_⟩
  · intro t_gap hgt hlt w heqv hτw
    rcases hchain.1 u w heqv with huw | hwu
    · rcases Relation.ReflTransGen.cases_head huw with rfl | ⟨y, hstep, hrest⟩
      · omega
      · have hyv : y = v := hnb.2.1 y hstep.1
        rw [hyv] at hrest
        have hle : τ v ≤ τ w := time_le_of_lineage hnb_causal hrest
        omega
    · have hle : τ w ≤ τ u := time_le_of_lineage hnb_causal hwu
      omega
  · intro w₁ w₂ hw₁ hw₂ hτ
    exact hchain.2 w₁ w₂ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hw₁) hw₂) hτ
  · intro hid
    exact hnot_lin (identity_imp_lineage hid)
  · intro judge
    rw [hsame.1, hsame.2]

end Relic.Book3IdentityModern
