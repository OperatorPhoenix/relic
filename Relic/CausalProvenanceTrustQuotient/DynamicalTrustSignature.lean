import Mathlib
import VerificationKernel.Mechanics.Core.Crystallization
import Relic.CausalProvenanceTrustQuotient.SignedMemoryAndLineage

/-!
# Causal Provenance — Dynamical Trust Signatures & Coarsest Quotient Fiber Dominance

Sections 4A and 4B (Part 1) of `CausalProvenanceTrustQuotient`: Dynamical Myhill–Nerode Trust
Signatures on `DeterministicSystem` (soundness, coarsest quotient universal property, coarsening
relative to `CrystalState`) and static Trust Signature quotients `TrustSig R` with Blackwell
post-processing factorization and maximal fiber indistinguishability.
-/

namespace Relic.CausalProvenanceTrustQuotient

set_option autoImplicit false

open scoped BigOperators
open Finset
open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

section PrivacyBoundedTrustSignatures

/-! ### 4A. Dynamical Myhill–Nerode Trust Signature on `DeterministicSystem` -/

section DynamicalTrustSignature

universe uSem uS uS'

/-- Reliance-only observation doctrine for a declared reliance verdict family `Verdict`. -/
def relianceObservation {D : OutcomeDoctrine.{uSem}}
    (Verdict : D.Color → Type uSem) : ObservationDoctrine.{uSem, uSem} D where
  Name := fun _ => PUnit
  Value := fun {c} _ => Verdict c

/-- Reliance-scoped deterministic system exposing only `rely` while keeping `X`'s exact dynamics. -/
def relianceSystem
    {D : OutcomeDoctrine.{uSem}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSem, uSem} D}
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    {Verdict : D.Color → Type uSem}
    (rely : (c : D.Color) → X.State c → Verdict c) :
    DeterministicSystem.{uSem, uS, uSem} D G (relianceObservation Verdict) where
  State := X.State
  observe := fun {c} _ x => rely c x
  evaluate := X.evaluate

/-- Dynamical Myhill–Nerode Trust Signature carrier `CrystalState (relianceSystem X rely) c`. -/
def DynamicalTrustSignature
    {D : OutcomeDoctrine.{uSem}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSem, uSem} D}
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    {Verdict : D.Color → Type uSem}
    (rely : (c : D.Color) → X.State c → Verdict c)
    (c : D.Color) : Type uS :=
  CrystalState (relianceSystem X rely) c

/-- Canonical projection from raw states/histories to their Dynamical Trust Signature. -/
def dynamicalTrustSigProj
    {D : OutcomeDoctrine.{uSem}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSem, uSem} D}
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    {Verdict : D.Color → Type uSem}
    (rely : (c : D.Color) → X.State c → Verdict c)
    (c : D.Color) : X.State c → DynamicalTrustSignature X rely c :=
  crystalQuotient (relianceSystem X rely) c

theorem dynamicalTrustSig_reliance_sound
    {D : OutcomeDoctrine.{uSem}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSem, uSem} D}
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    {Verdict : D.Color → Type uSem}
    (rely : (c : D.Color) → X.State c → Verdict c)
    {c : D.Color} {x y : X.State c}
    (heq : dynamicalTrustSigProj X rely c x = dynamicalTrustSigProj X rely c y) :
    rely c x = rely c y ∧
    completeSignature (relianceSystem X rely) c x =
      completeSignature (relianceSystem X rely) c y := by
  have hfe := (crystalQuotient_eq_iff (relianceSystem X rely) c x y).mp heq
  exact ⟨hfe 0 PUnit.unit,
    (futureEquivalent_iff_completeSignature_eq (X := relianceSystem X rely) c x y).mp hfe⟩

theorem dynamicalTrustSig_coarsest_quotient
    {D : OutcomeDoctrine.{uSem}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSem, uSem} D}
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    {Verdict : D.Color → Type uSem}
    (rely : (c : D.Color) → X.State c → Verdict c)
    {Y : DeterministicSystem.{uSem, uS', uSem} D G (relianceObservation Verdict)}
    (π : Hom (relianceSystem X rely) Y) :
    ∀ {c : D.Color} (x y : X.State c),
      π.toState c x = π.toState c y →
      dynamicalTrustSigProj X rely c x = dynamicalTrustSigProj X rely c y := by
  intro c x y hxy
  have hsig : completeSignature (relianceSystem X rely) c x =
      completeSignature (relianceSystem X rely) c y := by
    rw [← completeSignature_naturality π c x, ← completeSignature_naturality π c y, hxy]
  exact (crystalQuotient_eq_iff (relianceSystem X rely) c x y).mpr
    ((futureEquivalent_iff_completeSignature_eq (X := relianceSystem X rely) c x y).mpr hsig)

theorem crystal_coarsens_to_dynamicalTrustSig
    {D : OutcomeDoctrine.{uSem}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSem, uSem} D}
    (X : DeterministicSystem.{uSem, uS, uSem} D G O)
    {Verdict : D.Color → Type uSem}
    (rely : (c : D.Color) → X.State c → Verdict c)
    (hobs : ∀ {c : D.Color} (x y : X.State c),
      (∀ i : O.Name c, X.observe i x = X.observe i y) → rely c x = rely c y)
    {c : D.Color} {x y : X.State c}
    (hcr : crystalQuotient X c x = crystalQuotient X c y) :
    dynamicalTrustSigProj X rely c x = dynamicalTrustSigProj X rely c y := by
  have hfeX := (crystalQuotient_eq_iff X c x y).mp hcr
  have hdepth : ∀ n (d : D.Color) (u v : X.State d),
      DepthRelation X n d u v → DepthRelation (relianceSystem X rely) n d u v := by
    intro n; induction n with
    | zero => exact fun d u v h0 _ => hobs u v h0
    | succ n ih =>
      exact fun d u v hsucc => ⟨fun _ => hobs u v hsucc.1,
        fun a => OutcomeDoctrine.Outcome.Rel.mono (fun d' u' v' => ih d' u' v') (hsucc.2 a)⟩
  exact (crystalQuotient_eq_iff (relianceSystem X rely) c x y).mpr (fun n => hdepth n c x y (hfeX n))

theorem dynamicalTrustSig_strictly_coarser_than_crystal
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) :
    let X := pureNetSystem Unit (fun r _ => r)
    let rely : (c : (stepDoctrine Unit).Color) → X.State c → Bool :=
      fun _ (r : ℝ) => decide (0 < r)
    crystalQuotient X () r₁ ≠ crystalQuotient X () r₂ ∧
    dynamicalTrustSigProj X rely () r₁ = dynamicalTrustSigProj X rely () r₂ := by
  intro X rely
  refine ⟨fun heq => hne ((crystalQuotient_eq_iff X () r₁ r₂).mp heq 0 ()),
    (crystalQuotient_eq_iff (relianceSystem X rely) () r₁ r₂).mpr fun n => ?_⟩
  induction n with
  | zero => intro _; change decide (0 < r₁) = decide (0 < r₂); simp [hr₁, hr₂]
  | succ n ih =>
    exact ⟨fun _ => by change decide (0 < r₁) = decide (0 < r₂); simp [hr₁, hr₂],
      fun _ => OutcomeDoctrine.Outcome.Rel.live (R := DepthRelation (relianceSystem X rely) n) () () ih⟩

end DynamicalTrustSignature

/-! ### 4B (Part 1). Coarsest Sufficient Quotient & Fiber Dominance -/

section StaticTrustQuotient

variable {H V T : Type*}

def relianceSetoid (R : H → V) : Setoid H where
  r h₁ h₂ := R h₁ = R h₂
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

def TrustSig (R : H → V) : Type _ := Quotient (relianceSetoid R)

def trustSigMk (R : H → V) : H → TrustSig R := Quotient.mk (relianceSetoid R)

def trustSigEval (R : H → V) : TrustSig R → V := Quotient.lift R (fun _ _ h => h)

def IsSoundDisclosure (R : H → V) (π : H → T) : Prop :=
  ∀ h₁ h₂ : H, π h₁ = π h₂ → R h₁ = R h₂

theorem trustSig_sound (R : H → V) :
    IsSoundDisclosure R (trustSigMk R) ∧ ∀ h : H, trustSigEval R (trustSigMk R h) = R h :=
  ⟨fun _ _ h => Quotient.exact h, fun _ => rfl⟩

/-- **Coarsest Sufficient Quotient / Blackwell Post-Processing Theorem.** -/
theorem sound_disclosure_factors_through_trustSig
    [Nonempty H] {R : H → V} {π : H → T} (hsound : IsSoundDisclosure R π) :
    ∃ post : T → TrustSig R,
      (∀ h : H, post (π h) = trustSigMk R h) ∧
      (∀ post' : T → TrustSig R, (∀ h : H, post' (π h) = trustSigMk R h) →
        ∀ h : H, post' (π h) = post (π h)) := by
  classical
  let post : T → TrustSig R := fun t =>
    if ht : ∃ h : H, π h = t then trustSigMk R (Classical.choose ht)
    else trustSigMk R (Classical.arbitrary H)
  have hfac : ∀ h : H, post (π h) = trustSigMk R h := fun h => by
    have hex : ∃ h' : H, π h' = π h := ⟨h, rfl⟩
    simp only [post, dif_pos hex]
    exact Quotient.sound (hsound (Classical.choose hex) h (Classical.choose_spec hex))
  exact ⟨post, hfac, fun post' h' h => (h' h).trans (hfac h).symm⟩

def fiber [Fintype H] [DecidableEq T] (π : H → T) (h : H) : Finset H :=
  Finset.univ.filter fun h' => π h' = π h

theorem trustSig_fiber_dominance
    [Fintype H] [DecidableEq T] [DecidableEq V]
    {R : H → V} {π : H → T} (hsound : IsSoundDisclosure R π) (h : H) :
    fiber π h ⊆ Finset.univ.filter (fun h' => R h' = R h) ∧
    (fiber π h).card ≤ (Finset.univ.filter (fun h' => R h' = R h)).card := by
  have hsub : fiber π h ⊆ Finset.univ.filter (fun h' => R h' = R h) := fun h' hh' => by
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hh' ⊢
    exact hsound h' h hh'
  exact ⟨hsub, Finset.card_le_card hsub⟩

theorem trustSig_strict_fiber_gain
    [Fintype H] [DecidableEq T] [DecidableEq V]
    {R : H → V} {π : H → T} (hsound : IsSoundDisclosure R π)
    {h₁ h₂ : H} (hR : R h₁ = R h₂) (hleak : π h₁ ≠ π h₂) :
    (fiber π h₁).card < (Finset.univ.filter (fun h' => R h' = R h₁)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(trustSig_fiber_dominance hsound h₁).1, fun hEq => ?_⟩)
  have hmem : h₂ ∈ fiber π h₁ := hEq.symm ▸ (by simp [hR] : h₂ ∈ Finset.univ.filter fun h' => R h' = R h₁)
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hleak hmem.symm

end StaticTrustQuotient

end PrivacyBoundedTrustSignatures

end Relic.CausalProvenanceTrustQuotient
