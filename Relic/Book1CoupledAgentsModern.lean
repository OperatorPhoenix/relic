import Mathlib

/-!
# Book 1, Chapter 8 (`Coupled Agent Dynamics`) — Formal Layer A Laws (`RELIC 2.0`)

Machine-checked (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, pure
`NO DATA` general-law extent) formalization of the two structural Layer A pillars of
**Book 1, Chapter 8: Coupled Agent Dynamics** (formerly *Relational Calculus* in RELIC 1.0),
complementing the `14` alignment, smearing/decorrelation, lag-1 transfer, and no-reset
fragility/scar theorems already proved in
`Relic.RelationalCalculusModern`:

1. **Multi-Step Dyadic Blind-Spot Persistence & Independent-Chart / World-Forcing Closure
   (`B1C8-C05` #4, `B1C8-C07`, `§8.4` → Ch 9 Sheaf Bridge):**
   - `dyadic_shared_blind_spot_persists_all_steps`: by induction on `t : ℕ`, if two world states
     lie in the common observation kernel of a coupled dyad and the transition rule preserves
     that kernel under identical joint actions, no finite horizon of mutual interaction can
     distinguish them.
   - `cloned_third_chart_preserves_dyadic_blind_spot`: adding a third observer whose chart
     factors through `(πA, πB)` still leaves the blind spot identically unobservable for all `t`.
   - `independent_third_chart_breaks_dyadic_blind_spot`: an independent third chart separating
     `e₁, e₂` strictly breaks indistinguishability while all dyadic classifiers collapse.
   - `world_forcing_breaks_dyadic_blind_spot_in_one_step`: violation of kernel preservation by
     world dynamics breaks the blind spot in `1` step without requiring a third agent.

2. **Multi-Step Boundary Provenance Opacity, Off-Equilibrium Hollowness Separation &
   `V`-Corruption (`B1C8-C05` #2, `B1C8-C32`, relocated `B1.C7 §7.11`):**
   - `boundary_hollowness_indistinguishable_on_routine_slice`: by induction on `t : ℕ`, across
     any routine input sequence in `ERest`, an open-loop / Hollow mimic produces the exact same
     boundary transcript and agent-`A` internal state as a feedback-coupled counterparty.
   - `hollow_detection_requires_off_equilibrium_probe`: contrapositive necessity — distinguishing
     a feedback-coupled agent from a Hollow mimic within horizon `t` strictly requires at least
     one off-equilibrium probe `seq k ∉ ERest`.
   - `off_equilibrium_probe_separates_feedback_from_hollow`: an off-equilibrium probe where
     internal feedback diverges from surface mimicry yields a 1-step separating test while all
     routine-slice classifiers collapse.
   - `surface_invisible_v_corruption_degrades_representation`: formal characterization of
     boundary `V`-corrupting (deceptive) coupling — invisible to surface-only inspection while
     strictly increasing the counterparty's post-update representation error.
-/

namespace Relic.Book1CoupledAgentsModern

set_option autoImplicit false

/-! ## Section 1: Multi-Step Dyadic Blind-Spot Persistence & Chart / World-Forcing Closure -/

section DyadicBlindSpot

/-- Recursive `t`-step trajectory of two disjoint agents `(SA, SB)` coupled strictly through
a shared environment `E` via observation charts `(πA, πB)` and actions `(actA, actB)`. -/
def dyadTraj {SA SB E OA OB ActA ActB : Type*}
    (πA : E → OA) (πB : E → OB)
    (stepA : SA → OA → SA) (stepB : SB → OB → SB)
    (actA : SA → ActA) (actB : SB → ActB)
    (stepE : E → ActA → ActB → E) :
    ℕ → SA × SB × E → SA × SB × E
  | 0, st => st
  | k + 1, st =>
      let p := dyadTraj πA πB stepA stepB actA actB stepE k st
      (stepA p.1 (πA p.2.2), stepB p.2.1 (πB p.2.2), stepE p.2.2 (actA p.1) (actB p.2.1))

/-- **Multi-Step Dyadic Blind-Spot Persistence (`B1C8-C05` #4, `B1C8-C07`):**
If `e₁, e₂` lie in the common observation kernel `(πA e₁ = πA e₂ ∧ πB e₁ = πB e₂)` and
`stepE` preserves that kernel under identical joint actions, then across every horizon `t : ℕ`,
both agents' internal states and observations remain identically equal under `e₁` and `e₂`. -/
theorem dyadic_shared_blind_spot_persists_all_steps
    {SA SB E OA OB ActA ActB : Type*}
    (πA : E → OA) (πB : E → OB)
    (stepA : SA → OA → SA) (stepB : SB → OB → SB)
    (actA : SA → ActA) (actB : SB → ActB)
    (stepE : E → ActA → ActB → E)
    (hpres : ∀ e₁ e₂ a b,
      (πA e₁ = πA e₂ ∧ πB e₁ = πB e₂) →
      (πA (stepE e₁ a b) = πA (stepE e₂ a b) ∧ πB (stepE e₁ a b) = πB (stepE e₂ a b)))
    (sA₀ : SA) (sB₀ : SB) (e₁ e₂ : E)
    (h0 : πA e₁ = πA e₂ ∧ πB e₁ = πB e₂) :
    ∀ t : ℕ,
      (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₁)).1 =
        (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₂)).1 ∧
      (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₁)).2.1 =
        (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₂)).2.1 ∧
      πA (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₁)).2.2 =
        πA (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₂)).2.2 ∧
      πB (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₁)).2.2 =
        πB (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₂)).2.2 := by
  intro t
  induction t with
  | zero =>
      exact ⟨rfl, rfl, h0.1, h0.2⟩
  | succ k ih =>
      rcases ih with ⟨hA, hB, hπA, hπB⟩
      dsimp only [dyadTraj]
      have hstep := hpres
        (dyadTraj πA πB stepA stepB actA actB stepE k (sA₀, sB₀, e₁)).2.2
        (dyadTraj πA πB stepA stepB actA actB stepE k (sA₀, sB₀, e₂)).2.2
        (actA (dyadTraj πA πB stepA stepB actA actB stepE k (sA₀, sB₀, e₁)).1)
        (actB (dyadTraj πA πB stepA stepB actA actB stepE k (sA₀, sB₀, e₁)).2.1)
        ⟨hπA, hπB⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hA, hπA]
      · rw [hB, hπB]
      · rw [← hA, ← hB]
        exact hstep.1
      · rw [← hA, ← hB]
        exact hstep.2

/-- **Cloned Third-Chart Invariance (`B1C8-C05` #4):**
Adding a third agent whose observation chart `πC` factors through `(πA, πB)` does not break
a persistent dyadic blind spot at any step `t : ℕ`. -/
theorem cloned_third_chart_preserves_dyadic_blind_spot
    {SA SB E OA OB OC ActA ActB : Type*}
    (πA : E → OA) (πB : E → OB) (πC : E → OC)
    (hclone : ∃ f : OA × OB → OC, ∀ e : E, πC e = f (πA e, πB e))
    (stepA : SA → OA → SA) (stepB : SB → OB → SB)
    (actA : SA → ActA) (actB : SB → ActB)
    (stepE : E → ActA → ActB → E)
    (hpres : ∀ e₁ e₂ a b,
      (πA e₁ = πA e₂ ∧ πB e₁ = πB e₂) →
      (πA (stepE e₁ a b) = πA (stepE e₂ a b) ∧ πB (stepE e₁ a b) = πB (stepE e₂ a b)))
    (sA₀ : SA) (sB₀ : SB) (e₁ e₂ : E)
    (h0 : πA e₁ = πA e₂ ∧ πB e₁ = πB e₂) (t : ℕ) :
    πC (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₁)).2.2 =
      πC (dyadTraj πA πB stepA stepB actA actB stepE t (sA₀, sB₀, e₂)).2.2 := by
  rcases hclone with ⟨f, hf⟩
  have hpers := dyadic_shared_blind_spot_persists_all_steps
    πA πB stepA stepB actA actB stepE hpres sA₀ sB₀ e₁ e₂ h0 t
  rw [hf, hf, hpers.2.2.1, hpers.2.2.2]

/-- **Independent Third-Chart Blind-Spot Closure (`B1C8-C05` #4 → Ch 9 Sheaf Bridge):**
If `e₁, e₂` lie in the dyad's common observation kernel while an independent third chart `πC`
separates them (`πC e₁ ≠ πC e₂`), then every joint dyadic classifier collapses whereas there
exists a `πC`-classifier strictly separating `e₁` and `e₂`. -/
theorem independent_third_chart_breaks_dyadic_blind_spot
    {E OA OB OC : Type*}
    (πA : E → OA) (πB : E → OB) (πC : E → OC)
    (e₁ e₂ : E) (hker : πA e₁ = πA e₂ ∧ πB e₁ = πB e₂) (hind : πC e₁ ≠ πC e₂) :
    (∀ f : OA × OB → Bool, f (πA e₁, πB e₁) = f (πA e₂, πB e₂)) ∧
      (∃ g : OC → Bool, g (πC e₁) ≠ g (πC e₂)) := by
  classical
  constructor
  · intro f
    rw [hker.1, hker.2]
  · refine ⟨fun o => decide (o = πC e₁), ?_⟩
    simp [Ne.symm hind]

/-- **World-Forcing Closure Without a Third Agent (`B1C8-C05` #4 boundary condition):**
Even without a third chart, if world dynamics violate kernel preservation on `(e₁, e₂)` under
the dyad's joint action `(actA sA₀, actB sB₀)`, then at step `t = 1` at least one agent of the
dyad strictly receives distinct observations. -/
theorem world_forcing_breaks_dyadic_blind_spot_in_one_step
    {SA SB E OA OB ActA ActB : Type*}
    (πA : E → OA) (πB : E → OB)
    (stepA : SA → OA → SA) (stepB : SB → OB → SB)
    (actA : SA → ActA) (actB : SB → ActB)
    (stepE : E → ActA → ActB → E)
    (sA₀ : SA) (sB₀ : SB) (e₁ e₂ : E)
    (hforce : ¬ (πA (stepE e₁ (actA sA₀) (actB sB₀)) = πA (stepE e₂ (actA sA₀) (actB sB₀)) ∧
      πB (stepE e₁ (actA sA₀) (actB sB₀)) = πB (stepE e₂ (actA sA₀) (actB sB₀)))) :
    πA (dyadTraj πA πB stepA stepB actA actB stepE 1 (sA₀, sB₀, e₁)).2.2 ≠
        πA (dyadTraj πA πB stepA stepB actA actB stepE 1 (sA₀, sB₀, e₂)).2.2 ∨
      πB (dyadTraj πA πB stepA stepB actA actB stepE 1 (sA₀, sB₀, e₁)).2.2 ≠
        πB (dyadTraj πA πB stepA stepB actA actB stepE 1 (sA₀, sB₀, e₂)).2.2 := by
  dsimp only [dyadTraj]
  by_contra h
  exact hforce ⟨not_not.mp (fun hA => h (Or.inl hA)), not_not.mp (fun hB => h (Or.inr hB))⟩

end DyadicBlindSpot

/-! ## Section 2: Multi-Step Boundary Provenance Opacity, Hollowness & `V`-Corruption -/

section BoundaryHollownessAndVCorruption

/-- Recursive `t`-step trajectory of agent `A` observing counterparty `B`'s boundary emissions
along an interaction probe sequence `seq : ℕ → E`. -/
def boundaryTraj {SA SB E Obs : Type*}
    (stepA : SA → Obs → SA) (stepB : SB → E → SB) (outB : SB → E → Obs)
    (seq : ℕ → E) (sA₀ : SA) (sB₀ : SB) : ℕ → SA × SB
  | 0 => (sA₀, sB₀)
  | k + 1 =>
      let p := boundaryTraj stepA stepB outB seq sA₀ sB₀ k
      (stepA p.1 (outB p.2 (seq k)), stepB p.2 (seq k))

/-- **Multi-Step Boundary Provenance Opacity (`B1C8-C32`, `§8.4`):**
Whenever two counterparties `(stepB1, outB1)` (e.g., feedback-coupled) and `(stepB2, outB2)`
(e.g., open-loop / Hollow mimic) produce identical boundary emissions on the routine slice
`ERest`, any probe schedule staying within `ERest` for all `k < t` yields the exact same
observation transcript and agent-`A` internal state at step `t`. -/
theorem boundary_hollowness_indistinguishable_on_routine_slice
    {SA SB1 SB2 E Obs : Type*}
    (stepA : SA → Obs → SA)
    (stepB1 : SB1 → E → SB1) (outB1 : SB1 → E → Obs)
    (stepB2 : SB2 → E → SB2) (outB2 : SB2 → E → Obs)
    (ERest : Set E)
    (hmatch : ∀ s₁ s₂ e, e ∈ ERest → outB1 s₁ e = outB2 s₂ e)
    (seq : ℕ → E) (sA₀ : SA) (sB1₀ : SB1) (sB2₀ : SB2) :
    ∀ t : ℕ, (∀ k < t, seq k ∈ ERest) →
      (boundaryTraj stepA stepB1 outB1 seq sA₀ sB1₀ t).1 =
        (boundaryTraj stepA stepB2 outB2 seq sA₀ sB2₀ t).1 ∧
      (∀ k < t,
        outB1 (boundaryTraj stepA stepB1 outB1 seq sA₀ sB1₀ k).2 (seq k) =
          outB2 (boundaryTraj stepA stepB2 outB2 seq sA₀ sB2₀ k).2 (seq k)) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨rfl, ?_⟩
      intro k hk
      exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
      intro hseq
      have hprev := ih (fun k hk => hseq k (Nat.lt_succ_of_lt hk))
      have hm : seq m ∈ ERest := hseq m (Nat.lt_succ_self m)
      have houtm :
          outB1 (boundaryTraj stepA stepB1 outB1 seq sA₀ sB1₀ m).2 (seq m) =
            outB2 (boundaryTraj stepA stepB2 outB2 seq sA₀ sB2₀ m).2 (seq m) :=
        hmatch _ _ (seq m) hm
      refine ⟨?_, ?_⟩
      · dsimp only [boundaryTraj]
        rw [hprev.1, houtm]
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hprev.2 k hlt
        · exact houtm

/-- **Off-Equilibrium Probe Necessity (`B1C8-C32`):**
Contrapositive of `boundary_hollowness_indistinguishable_on_routine_slice`: if agent `A`
reaches distinct internal states against the two counterparties within horizon `t`, the
interaction sequence MUST have exited the routine slice `ERest` at some step `k < t`. -/
theorem hollow_detection_requires_off_equilibrium_probe
    {SA SB1 SB2 E Obs : Type*}
    (stepA : SA → Obs → SA)
    (stepB1 : SB1 → E → SB1) (outB1 : SB1 → E → Obs)
    (stepB2 : SB2 → E → SB2) (outB2 : SB2 → E → Obs)
    (ERest : Set E)
    (hmatch : ∀ s₁ s₂ e, e ∈ ERest → outB1 s₁ e = outB2 s₂ e)
    (seq : ℕ → E) (sA₀ : SA) (sB1₀ : SB1) (sB2₀ : SB2) (t : ℕ)
    (hsep : (boundaryTraj stepA stepB1 outB1 seq sA₀ sB1₀ t).1 ≠
      (boundaryTraj stepA stepB2 outB2 seq sA₀ sB2₀ t).1) :
    ∃ k < t, seq k ∉ ERest := by
  by_contra hno
  have hall : ∀ k < t, seq k ∈ ERest := by
    intro k hk
    by_contra hnot
    exact hno ⟨k, hk, hnot⟩
  exact hsep (boundary_hollowness_indistinguishable_on_routine_slice
    stepA stepB1 outB1 stepB2 outB2 ERest hmatch seq sA₀ sB1₀ sB2₀ t hall).1

/-- **Off-Equilibrium Separation Witness (`B1C8-C32`):**
Whenever an off-equilibrium probe `e_probe ∉ ERest` exposes divergence between feedback-coupled
and Hollow outputs, every routine-slice classifier collapses while there exists a 1-step
boundary classifier on `Obs` strictly separating the two counterparties. -/
theorem off_equilibrium_probe_separates_feedback_from_hollow
    {SB1 SB2 E Obs : Type*}
    (outB1 : SB1 → E → Obs) (outB2 : SB2 → E → Obs)
    (ERest : Set E)
    (hmatch : ∀ s₁ s₂ e, e ∈ ERest → outB1 s₁ e = outB2 s₂ e)
    (s₁ : SB1) (s₂ : SB2) (eProbe : E)
    (hdiv : outB1 s₁ eProbe ≠ outB2 s₂ eProbe) :
    eProbe ∉ ERest ∧
      (∀ e ∈ ERest, ∀ judge : Obs → Bool, judge (outB1 s₁ e) = judge (outB2 s₂ e)) ∧
      (∃ judge : Obs → Bool, judge (outB1 s₁ eProbe) ≠ judge (outB2 s₂ eProbe)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    exact hdiv (hmatch s₁ s₂ eProbe hmem)
  · intro e he judge
    rw [hmatch s₁ s₂ e he]
  · refine ⟨fun o => decide (o = outB1 s₁ eProbe), ?_⟩
    simp [Ne.symm hdiv]

/-- **Surface-Invisible `V`-Corrupting Coupling (`B1C8-C05` #2, relocated `B1.C7 §7.11`):**
Formalizes boundary `V`-corruption (deception stripped of psychological gloss): if an agent's
boundary emission `eDec` matches baseline `eBase` on the surface presentation map `surf` while
strictly increasing counterparty `B`'s post-update representation error against ground truth
`eTrue`, then every surface-only detector collapses (`d (surf eDec) = d (surf eBase)`) even as
`B`'s internal visibility strictly degrades (`0 < errB (stepB sB eDec) eTrue - errB (stepB sB eBase) eTrue`). -/
theorem surface_invisible_v_corruption_degrades_representation
    {SB E Surf ETrue : Type*}
    (surf : E → Surf) (stepB : SB → E → SB) (errB : SB → ETrue → ℝ)
    (sB : SB) (eBase eDec : E) (eTrue : ETrue)
    (hsurf : surf eDec = surf eBase)
    (hdeg : errB (stepB sB eBase) eTrue < errB (stepB sB eDec) eTrue) :
    (∀ d : Surf → Bool, d (surf eDec) = d (surf eBase)) ∧
      0 < errB (stepB sB eDec) eTrue - errB (stepB sB eBase) eTrue := by
  exact ⟨fun d => by rw [hsurf], sub_pos.mpr hdeg⟩

end BoundaryHollownessAndVCorruption

end Relic.Book1CoupledAgentsModern
