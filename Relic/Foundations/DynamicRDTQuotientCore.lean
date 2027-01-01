import Mathlib
import VerificationKernel.Mechanics.Core.Crystallization

/-!
# Dynamical RDT Quotient Equivalence Core

Pure `VerificationKernel.Mechanics.Core.Crystallization` foundation leaf extracted for `Relic`.
-/

namespace Relic.Foundations.DynamicRDTQuotientCore

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

section HomIsoCore

universe uSemantic uState uState'

variable
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}

/-- An isomorphism between two deterministic systems over the same doctrine. -/
structure HomIso
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D G O)
    (Y : DeterministicSystem.{uSemantic, uState', uSemantic} D G O) where
  toHom : Hom X Y
  invHom : Hom Y X
  left_inv : Hom.comp invHom toHom = Hom.id X
  right_inv : Hom.comp toHom invHom = Hom.id Y

end HomIsoCore

section DynamicalRDTEquivalence

universe uSem uS uS' uS''

variable
    {D : OutcomeDoctrine.{uSem}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSem, uSem} D}

/-- **Dynamical RDT Equivalence (`SameDynamicRDT`):**
Two deterministic architectures `X, Y` over the same intervention doctrine `(D, G, O)` have the
same Dynamical RDT when their crystallized effective-quotient systems are isomorphic. -/
def SameDynamicRDT
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    (Y : DeterministicSystem.{uSem, uS', uSem} D G O) : Prop :=
  Nonempty (HomIso (crystalSystem X) (crystalSystem Y))

/-- Reflexivity of `HomIso`. -/
def homIsoRefl (X : DeterministicSystem.{uSem, uS, uSem} D G O) : HomIso X X where
  toHom := Hom.id X
  invHom := Hom.id X
  left_inv := Hom.ext fun _ _ => rfl
  right_inv := Hom.ext fun _ _ => rfl

/-- Symmetry of `HomIso`. -/
def homIsoSymm
    {X : DeterministicSystem.{uSem, uS, uSem} D G O}
    {Y : DeterministicSystem.{uSem, uS', uSem} D G O}
    (e : HomIso X Y) : HomIso Y X where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitivity of `HomIso`. -/
def homIsoTrans
    {X : DeterministicSystem.{uSem, uS, uSem} D G O}
    {Y : DeterministicSystem.{uSem, uS', uSem} D G O}
    {Z : DeterministicSystem.{uSem, uS'', uSem} D G O}
    (e₁ : HomIso X Y) (e₂ : HomIso Y Z) : HomIso X Z where
  toHom := Hom.comp e₂.toHom e₁.toHom
  invHom := Hom.comp e₁.invHom e₂.invHom
  left_inv := Hom.ext fun c x => by
    have h2 := congrArg (fun k : Hom Y Y => k.toState c (e₁.toHom.toState c x)) e₂.left_inv
    change e₂.invHom.toState c (e₂.toHom.toState c (e₁.toHom.toState c x)) =
      e₁.toHom.toState c x at h2
    change e₁.invHom.toState c (e₂.invHom.toState c (e₂.toHom.toState c (e₁.toHom.toState c x))) = x
    rw [h2]
    exact congrArg (fun k : Hom X X => k.toState c x) e₁.left_inv
  right_inv := Hom.ext fun c z => by
    have h1 := congrArg (fun k : Hom Y Y => k.toState c (e₂.invHom.toState c z)) e₁.right_inv
    change e₁.toHom.toState c (e₁.invHom.toState c (e₂.invHom.toState c z)) =
      e₂.invHom.toState c z at h1
    change e₂.toHom.toState c (e₁.toHom.toState c (e₁.invHom.toState c (e₂.invHom.toState c z))) = z
    rw [h1]
    exact congrArg (fun k : Hom Z Z => k.toState c z) e₂.right_inv

theorem sameDynamicRDT_refl (X : DeterministicSystem.{uSem, uS, uSem} D G O) :
    SameDynamicRDT X X := ⟨homIsoRefl (crystalSystem X)⟩

theorem sameDynamicRDT_symm
    {X : DeterministicSystem.{uSem, uS, uSem} D G O}
    {Y : DeterministicSystem.{uSem, uS', uSem} D G O}
    (h : SameDynamicRDT X Y) : SameDynamicRDT Y X :=
  h.elim fun e => ⟨homIsoSymm e⟩

theorem sameDynamicRDT_trans
    {X : DeterministicSystem.{uSem, uS, uSem} D G O}
    {Y : DeterministicSystem.{uSem, uS', uSem} D G O}
    {Z : DeterministicSystem.{uSem, uS'', uSem} D G O}
    (h₁ : SameDynamicRDT X Y) (h₂ : SameDynamicRDT Y Z) : SameDynamicRDT X Z :=
  h₁.elim fun e₁ => h₂.elim fun e₂ => ⟨homIsoTrans e₁ e₂⟩

private theorem completeSignature_crystal_eq
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    (c : D.Color) (q : CrystalState X c) :
    completeSignature (crystalSystem X) c q = crystalSignatureInclusion X c q :=
  Quotient.inductionOn q fun x => completeSignature_naturality (crystalProjection X) c x

/-- **Cross-System Signature Equality Preserves Observations & Transitions:**
If two states `x : X.State c` and `y : Y.State c` in DIFFERENT systems have identical
`completeSignature`, then their immediate observations coincide and every generator `a` produces
matching outcome constructors (`live`, `nonlive`, `excluded`) with matching complete signatures
on live successors! -/
theorem completeSignature_eq_obs_and_eval
    {X : DeterministicSystem.{uSem, uS, uSem} D G O}
    {Y : DeterministicSystem.{uSem, uS', uSem} D G O}
    {c : D.Color} {x : X.State c} {y : Y.State c}
    (hsig : completeSignature X c x = completeSignature Y c y) :
    (∀ i : O.Name c, X.observe i x = Y.observe i y) ∧
    (∀ a : G.Generator c,
      OutcomeDoctrine.Outcome.map (completeSignature X) (X.evaluate a x) =
        OutcomeDoctrine.Outcome.map (completeSignature Y) (Y.evaluate a y)) := by
  refine ⟨fun i => congrFun (congrFun hsig 0) i, fun a => ?_⟩
  have hstep : ∀ n : ℕ,
      OutcomeDoctrine.Outcome.map (depthSignature X n) (X.evaluate a x) =
        OutcomeDoctrine.Outcome.map (depthSignature Y n) (Y.evaluate a y) :=
    fun n => congrFun (congrArg Prod.snd (congrFun hsig (n + 1))) a
  have h0 := hstep 0
  cases hx : X.evaluate a x <;> cases hy : Y.evaluate a y
  · rw [hx, hy] at h0
    simp only [OutcomeDoctrine.Outcome.map_live] at h0 ⊢
    injection h0 with htag hlbl _
    subst htag; cases hlbl; congr 1
    funext n
    have hn := hstep n; rw [hx, hy] at hn
    simp only [OutcomeDoctrine.Outcome.map_live] at hn; injection hn
  · rw [hx, hy] at h0; simp at h0
  · rw [hx, hy] at h0; simp at h0
  · rw [hx, hy] at h0; simp at h0
  · rw [hx, hy] at h0
    simp only [OutcomeDoctrine.Outcome.map_nonlive] at h0 ⊢
    injection h0 with htag hpay; subst htag; cases hpay; rfl
  · rw [hx, hy] at h0; simp at h0
  · rw [hx, hy] at h0; simp at h0
  · rw [hx, hy] at h0; simp at h0
  · rfl

private def homOfCrystalSigEq
    {A : DeterministicSystem.{uSem, uS, uSem} D G O}
    {B : DeterministicSystem.{uSem, uS', uSem} D G O}
    (f : (c : D.Color) → CrystalState A c → CrystalState B c)
    (hsig : ∀ (c : D.Color) (q : CrystalState A c),
      completeSignature (crystalSystem B) c (f c q) = completeSignature (crystalSystem A) c q) :
    Hom (crystalSystem A) (crystalSystem B) where
  toState := f
  observe_naturality := fun {_} i q => (completeSignature_eq_obs_and_eval (hsig _ q)).1 i
  evaluate_naturality := fun {c} a q => by
    have hev := (completeSignature_eq_obs_and_eval (hsig c q)).2 a
    have hinj : ∀ d : D.Color, Function.Injective (completeSignature (crystalSystem B) d) :=
      fun d _ _ h12 => by
        rw [completeSignature_crystal_eq B d, completeSignature_crystal_eq B d] at h12
        exact crystalSignatureInclusion_injective B d h12
    cases hx : (crystalSystem A).evaluate a q <;> cases hy : (crystalSystem B).evaluate a (f c q)
    · rw [hx, hy] at hev
      simp only [OutcomeDoctrine.Outcome.map_live] at hev ⊢
      injection hev with htag hlbl hnext
      cases htag; cases hlbl; congr 1
      exact hinj _ ((hsig _ _).trans (eq_of_heq hnext).symm)
    · rw [hx, hy] at hev; simp at hev
    · rw [hx, hy] at hev; simp at hev
    · rw [hx, hy] at hev; simp at hev
    · rw [hx, hy] at hev
      simp only [OutcomeDoctrine.Outcome.map_nonlive] at hev ⊢
      injection hev with htag hpay; subst htag; cases hpay; rfl
    · rw [hx, hy] at hev; simp at hev
    · rw [hx, hy] at hev; simp at hev
    · rw [hx, hy] at hev; simp at hev
    · rfl

/-- Canonical system isomorphism between `crystalSystem X` and `crystalSystem Y` constructed purely
from black-box equality of complete `𝒢`-intervention signature ranges! -/
noncomputable def crystalIsoOfSignatureRangeEq
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    (Y : DeterministicSystem.{uSem, uS', uSem} D G O)
    (hRange : ∀ c : D.Color,
      Set.range (completeSignature X c) = Set.range (completeSignature Y c)) :
    HomIso (crystalSystem X) (crystalSystem Y) := by
  have hiff : ∀ (c : D.Color) (s : CompleteFiniteFuture D G O c),
      (∃ x : X.State c, completeSignature X c x = s) ↔
        (∃ y : Y.State c, completeSignature Y c y = s) :=
    fun c s => show s ∈ Set.range (completeSignature X c) ↔ s ∈ Set.range (completeSignature Y c)
      by rw [hRange c]
  let eqv : (c : D.Color) → CrystalState X c ≃ CrystalState Y c := fun c =>
    (crystalSignatureEquiv X c).trans
      ((Equiv.subtypeEquivRight (hiff c)).trans (crystalSignatureEquiv Y c).symm)
  have hsig_fwd : ∀ (c : D.Color) (q : CrystalState X c),
      completeSignature (crystalSystem Y) c (eqv c q) = completeSignature (crystalSystem X) c q := by
    intro c q
    rw [completeSignature_crystal_eq Y c, completeSignature_crystal_eq X c]
    change (crystalToRealizedSignature Y c
      (realizedSignatureToCrystal Y c ⟨crystalSignatureInclusion X c q, _⟩)).val = _
    rw [crystalToRealizedSignature_backward]
  have hsig_bwd : ∀ (c : D.Color) (q : CrystalState Y c),
      completeSignature (crystalSystem X) c ((eqv c).symm q) =
        completeSignature (crystalSystem Y) c q := fun c q => by
    have h := hsig_fwd c ((eqv c).symm q)
    rw [(eqv c).apply_symm_apply] at h; exact h.symm
  exact {
    toHom := homOfCrystalSigEq (fun c => eqv c) hsig_fwd
    invHom := homOfCrystalSigEq (fun c => (eqv c).symm) hsig_bwd
    left_inv := Hom.ext fun c q => (eqv c).symm_apply_apply q
    right_inv := Hom.ext fun c q => (eqv c).apply_symm_apply q
  }

private theorem signature_mem_range_of_crystalHom
    {A : DeterministicSystem.{uSem, uS, uSem} D G O}
    {B : DeterministicSystem.{uSem, uS', uSem} D G O}
    (f : Hom (crystalSystem A) (crystalSystem B)) (c : D.Color) (a : A.State c) :
    completeSignature A c a ∈ Set.range (completeSignature B c) := by
  obtain ⟨b, hb⟩ := crystalQuotient_surjective B c (f.toState c (crystalQuotient A c a))
  refine ⟨b, ?_⟩
  have h1 : completeSignature (crystalSystem A) c (crystalQuotient A c a) =
      completeSignature A c a := completeSignature_naturality (crystalProjection A) c a
  have h2 := completeSignature_naturality f c (crystalQuotient A c a)
  have h3 : completeSignature (crystalSystem B) c (crystalQuotient B c b) =
      completeSignature B c b := completeSignature_naturality (crystalProjection B) c b
  rw [← h3, hb, h2, h1]

/-- **Black-Box Substrate-Agnostic Dynamical RDT Uniqueness Theorem:**
Two arbitrary deterministic architectures `X, Y` over `(D, G, O)` have canonically isomorphic
Dynamical RDTs (`SameDynamicRDT X Y`) **if and only if** they realize the exact same set of
complete `𝒢`-intervention signatures on every color — completely independent of internal
components or state-space representations! -/
theorem signature_range_iff_crystal_iso
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    (Y : DeterministicSystem.{uSem, uS', uSem} D G O) :
    SameDynamicRDT X Y ↔
      ∀ c : D.Color, Set.range (completeSignature X c) = Set.range (completeSignature Y c) :=
  ⟨fun ⟨e⟩ c => Set.ext fun _ =>
    ⟨fun ⟨x, hx⟩ => hx ▸ signature_mem_range_of_crystalHom e.toHom c x,
     fun ⟨y, hy⟩ => hy ▸ signature_mem_range_of_crystalHom e.invHom c y⟩,
   fun hRange => ⟨crystalIsoOfSignatureRangeEq X Y hRange⟩⟩

end DynamicalRDTEquivalence

end Relic.Foundations.DynamicRDTQuotientCore
