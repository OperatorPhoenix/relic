import Mathlib
import VerificationKernel.Mechanics.Core.Crystallization
import Relic.Foundations.DynamicRDTQuotientCore
import Relic.Foundations.ControlFlipLaw

/-!
# Causal Provenance — Signed Memory, Lineage-Relative Rollback & 3-Way Separation

Sections 1–3 of `CausalProvenanceTrustQuotient`: countervailing signed memory (`B1.C5`) wired into
`ControlFlipLaw`, lineage-relative rollback and replacement-race obstruction, and the 3-way
separation theorem + restart-replay sufficiency wired into `Crystallization` and
`DynamicRDTQuotientEquivalence`.
-/

namespace Relic.CausalProvenanceTrustQuotient

set_option autoImplicit false

open scoped BigOperators
open Finset
open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem
open Relic.Foundations.DynamicRDTQuotientCore
open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw
open Relic.Foundations.ControlFlipLaw

/-! ## Section 1: Countervailing Signed Memory (`B1.C5`) & `ControlFlipLaw` Bridge -/

section SignedMemoryBridge

/-- RELIC `B1.C5` signed memory record `C_eff = base + Δ_fac + Δ_inh`, storing `inh := -Δ_inh ≥ 0`. -/
structure SignedMemoryState where
  base : ℝ
  fac : ℝ
  inh : ℝ

/-- Effective net scalar `C_eff = base + fac - inh`. -/
def SignedMemoryState.net (m : SignedMemoryState) : ℝ :=
  m.base + m.fac - m.inh

/-- Exact 3-slot signed contributor fan `[base, fac, -inh]` over `Fin 3`. -/
def SignedMemoryState.fan (m : SignedMemoryState) : Fin 3 → ℝ :=
  ![m.base, m.fac, -m.inh]

theorem signedMemory_fanMargin (m : SignedMemoryState) :
    fanMargin Finset.univ m.fan = m.net := by
  unfold fanMargin SignedMemoryState.fan SignedMemoryState.net
  simp [Fin.sum_univ_three]; ring

theorem signedMemory_posMass {m : SignedMemoryState}
    (hb : 0 ≤ m.base) (hf : 0 ≤ m.fac) (hi : 0 ≤ m.inh) :
    posMass Finset.univ m.fan = m.base + m.fac := by
  unfold posMass SignedMemoryState.fan
  simp [Fin.sum_univ_three, max_eq_left hb, max_eq_left hf, max_eq_right (neg_nonpos.mpr hi)]

theorem signedMemory_negMass {m : SignedMemoryState}
    (hb : 0 ≤ m.base) (hf : 0 ≤ m.fac) (hi : 0 ≤ m.inh) :
    negMass Finset.univ m.fan = m.inh := by
  unfold negMass SignedMemoryState.fan
  simp [Fin.sum_univ_three, max_eq_right (neg_nonpos.mpr hb), max_eq_right (neg_nonpos.mpr hf),
    max_eq_left hi]

theorem signedMemory_grossMass {m : SignedMemoryState}
    (hb : 0 ≤ m.base) (hf : 0 ≤ m.fac) (hi : 0 ≤ m.inh) :
    grossMass Finset.univ m.fan = m.base + m.fac + m.inh := by
  have h := posMass_add_negMass Finset.univ m.fan
  rw [signedMemory_posMass hb hf hi, signedMemory_negMass hb hf hi] at h
  exact h.symm

/-- Exact `B1.C5`–`C100` condition-number and flip-radius identities. -/
theorem signedMemory_kappa_exact {m : SignedMemoryState}
    (hb : 0 ≤ m.base) (hf : 0 ≤ m.fac) (hi : 0 ≤ m.inh) (hnet : 0 < m.net) :
    kappa Finset.univ m.fan = 2 * classShare Finset.univ m.fan - 1 ∧
    kappa Finset.univ m.fan = 1 + 2 * m.inh / m.net ∧
    flipRadius Finset.univ m.fan = m.net / (m.base + m.fac + m.inh) := by
  have hM : fanMargin Finset.univ m.fan ≠ 0 := by rw [signedMemory_fanMargin]; exact hnet.ne'
  refine ⟨kappa_eq_two_classShare_sub_one hM, ?_,
    by rw [flipRadius_eq_margin_div_grossMass, signedMemory_fanMargin, signedMemory_grossMass hb hf hi]⟩
  unfold kappa
  rw [signedMemory_grossMass hb hf hi, signedMemory_fanMargin]
  have hne : m.net ≠ 0 := hnet.ne'
  unfold SignedMemoryState.net at hne ⊢
  field_simp [hne]; ring

/-- Clean zero-opposition memory state `(base, 0, 0)`. -/
def cleanMemory (base : ℝ) : SignedMemoryState := ⟨base, 0, 0⟩

/-- Countervailing balanced-opposition memory state `(base, c, c)` with identical net `base`. -/
def opposedMemory (base c : ℝ) : SignedMemoryState := ⟨base, c, c⟩

theorem clean_opposed_same_net (base c : ℝ) :
    (cleanMemory base).net = base ∧ (opposedMemory base c).net = base := by
  simp [cleanMemory, opposedMemory, SignedMemoryState.net]

/-- **Countervailing Signed-Memory Fragility Window Theorem:**
For `base > 0`, `c > 0`, and `ε ∈ (base / (base + 2c), 1)`, `cleanMemory base` is flip-free under
every `ε`-admissible perturbation while `opposedMemory base c` has identical net `base` yet flips
negative under an explicit `ε`-admissible perturbation. -/
theorem balanced_opposition_fragility_window {base c ε : ℝ}
    (hbase : 0 < base) (hc : 0 < c)
    (hε_lo : base / (base + 2 * c) < ε) (hε_hi : ε < 1) :
    let mc := cleanMemory base
    let mo := opposedMemory base c
    mc.net = mo.net ∧
    kappa Finset.univ mc.fan = 1 ∧
    kappa Finset.univ mo.fan = 1 + 2 * c / base ∧
    kappa Finset.univ mc.fan < kappa Finset.univ mo.fan ∧
    flipRadius Finset.univ mc.fan = 1 ∧
    flipRadius Finset.univ mo.fan = base / (base + 2 * c) ∧
    (∀ δ : Fin 3 → ℝ, AdmissibleRel Finset.univ mc.fan ε δ →
      0 < fanMargin Finset.univ (fun i => mc.fan i + δ i)) ∧
    (AdmissibleRel Finset.univ mo.fan ε (adversarialPert mo.fan ε) ∧
      fanMargin Finset.univ (fun i => mo.fan i + adversarialPert mo.fan ε i) < 0) := by
  intro mc mo
  have hnet_c : 0 < mc.net := by simpa [mc, cleanMemory, SignedMemoryState.net] using hbase
  have hnet_o : 0 < mo.net := by simpa [mo, opposedMemory, SignedMemoryState.net] using hbase
  have hM_c : 0 < fanMargin Finset.univ mc.fan := by rw [signedMemory_fanMargin]; exact hnet_c
  have hM_o : 0 < fanMargin Finset.univ mo.fan := by rw [signedMemory_fanMargin]; exact hnet_o
  have hkc := signedMemory_kappa_exact hbase.le le_rfl le_rfl hnet_c
  have hko := signedMemory_kappa_exact hbase.le hc.le hc.le hnet_o
  have hkc_eq : kappa Finset.univ mc.fan = 1 := by simpa [mc, cleanMemory] using hkc.2.1
  have hko_eq : kappa Finset.univ mo.fan = 1 + 2 * c / base := by
    simpa [mo, opposedMemory, SignedMemoryState.net] using hko.2.1
  have hrc_eq : flipRadius Finset.univ mc.fan = 1 := by unfold flipRadius; rw [hkc_eq, inv_one]
  have hro_eq : flipRadius Finset.univ mo.fan = base / (base + 2 * c) := by
    have h2 := hko.2.2
    rw [show mo.base + mo.fac + mo.inh = base + 2 * c by simp [mo, opposedMemory]; ring,
      show mo.net = base by simp [mo, opposedMemory, SignedMemoryState.net]] at h2
    exact h2
  refine ⟨by simp [mc, mo, cleanMemory, opposedMemory, SignedMemoryState.net],
    hkc_eq, hko_eq, by rw [hkc_eq, hko_eq]; linarith [div_pos (by linarith : 0 < 2 * c) hbase],
    hrc_eq, hro_eq,
    fun δ hadm => no_flip_of_lt_flipRadius hM_c (hrc_eq.symm ▸ hε_hi) hadm,
    adversary_flips_of_gt_flipRadius hM_o (hro_eq.symm ▸ hε_lo)⟩

/-- **General Finite-Fan Countervailing Memory Separation:**
Balanced `(+c, -c)` cancellation injection opens the strict fragility window `(r*(s', g), r*(s, f))`. -/
theorem general_fan_opposition_fragility_window {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f g : ι → ℝ} {a b : ι} {c ε : ℝ}
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (hc : 0 < c)
    (hM : 0 < fanMargin s f)
    (hga : g a = c) (hgb : g b = -c) (hgs : ∀ i ∈ s, g i = f i)
    (hε_lo : flipRadius (insert a (insert b s)) g < ε)
    (hε_hi : ε < flipRadius s f) :
    let s' := insert a (insert b s)
    fanMargin s' g = fanMargin s f ∧
    (∀ δ : ι → ℝ, AdmissibleRel s f ε δ → 0 < fanMargin s (fun i => f i + δ i)) ∧
    (AdmissibleRel s' g ε (adversarialPert g ε) ∧
      fanMargin s' (fun i => g i + adversarialPert g ε i) < 0) := by
  intro s'
  have hinj := cancellation_injection_exact ha hb hab hc hM hga hgb hgs
  exact ⟨hinj.1, fun δ hadm => no_flip_of_lt_flipRadius hM hε_hi hadm,
    adversary_flips_of_gt_flipRadius (hinj.1.symm ▸ hM) hε_lo⟩

end SignedMemoryBridge

/-! ## Section 2: Lineage-Relative Rollback Theorem (`CF-07`, `CF-21`) -/

section LineageRelativeRollback

/-- **Lineage-Relative Rollback Theorem (`↔`):**
A left inverse `comp` on `fwd '' D` is a true two-sided inverse at `y` restoring an admissible
pre-state in `D` iff `y ∈ fwd '' D`. -/
theorem compensating_reset_inverse_iff_in_causal_image
    {α β : Type*} {D : Set α} {fwd : α → β} {comp : β → α}
    (hleft : ∀ x ∈ D, comp (fwd x) = x) (y : β) :
    (comp y ∈ D ∧ fwd (comp y) = y) ↔ y ∈ fwd '' D :=
  ⟨fun ⟨hm, hi⟩ => ⟨comp y, hm, hi⟩, fun ⟨x, hxD, hEq⟩ => by subst hEq; rw [hleft x hxD]; exact ⟨hxD, rfl⟩⟩

theorem forward_injOn_of_left_inv
    {α β : Type*} {D : Set α} {fwd : α → β} {comp : β → α}
    (hleft : ∀ x ∈ D, comp (fwd x) = x) :
    Set.InjOn fwd D := fun x₁ hx₁ x₂ hx₂ hEq => by rw [← hleft x₁ hx₁, ← hleft x₂ hx₂, hEq]

/-- **Endpoint-Blind Rollback Failure Under Replacement Race:**
Any endpoint-only compensating reset fails to invert a replacement-race successor `y₂ ∉ fwd '' D`
sharing the same projected endpoint `proj y₂ = proj (fwd x₀)`. -/
theorem endpoint_blind_rollback_fails_on_replacement_race
    {α β E : Type*} {D : Set α} {fwd : α → β} {proj : β → E} {comp_blind : E → α}
    (hleft : ∀ x ∈ D, comp_blind (proj (fwd x)) = x)
    {x₀ : α} (hx₀ : x₀ ∈ D)
    {y₂ : β} (hrace_ep : proj y₂ = proj (fwd x₀)) (hrace_out : y₂ ∉ fwd '' D) :
    comp_blind (proj y₂) = x₀ ∧
    fwd (comp_blind (proj y₂)) = fwd x₀ ∧
    fwd (comp_blind (proj y₂)) ≠ y₂ := by
  have hcomp : comp_blind (proj y₂) = x₀ := by rw [hrace_ep, hleft x₀ hx₀]
  exact ⟨hcomp, by rw [hcomp], by rw [hcomp]; exact fun hEq => hrace_out ⟨x₀, hx₀, hEq⟩⟩

/-- Lineage-guarded compensating reset requiring a decidable ownership witness `own : β → Prop`. -/
noncomputable def guardedRollback {α β : Type*} (own : β → Prop) [DecidablePred own]
    (comp : β → α) (y : β) : Option α :=
  if own y then some (comp y) else none

/-- **Soundness & Completeness of Lineage-Guarded Rollback.** -/
theorem guarded_rollback_sound_and_complete
    {α β : Type*} {D : Set α} {fwd : α → β} {comp : β → α}
    {own : β → Prop} [DecidablePred own]
    (hleft : ∀ x ∈ D, comp (fwd x) = x)
    (hown : ∀ y, own y ↔ y ∈ fwd '' D) :
    (∀ y x, guardedRollback own comp y = some x ↔ (x ∈ D ∧ fwd x = y)) ∧
    (∀ y, guardedRollback own comp y = none ↔ y ∉ fwd '' D) := by
  have hinj := forward_injOn_of_left_inv hleft
  refine ⟨fun y x => ?_, fun y => ?_⟩
  · unfold guardedRollback
    by_cases hy : own y
    · rw [if_pos hy, Option.some.injEq]
      have hrec := (compensating_reset_inverse_iff_in_causal_image hleft y).mpr ((hown y).mp hy)
      exact ⟨fun hEq => hEq ▸ hrec, fun ⟨hxD, hfx⟩ => hinj hrec.1 hxD (hrec.2.trans hfx.symm)⟩
    · rw [if_neg hy]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hxD, hfx⟩
      exact hy ((hown y).mpr ⟨x, hxD, hfx⟩)
  · unfold guardedRollback
    by_cases hy : own y
    · simp [hy, (hown y).mp hy]
    · rw [if_neg hy]; simp only [true_iff]; exact fun himg => hy ((hown y).mpr himg)

theorem post_action_rollback_iff
    {α β : Type*} {D : Set α} {fwd : α → β} {comp : β → α}
    (hleft : ∀ x ∈ D, comp (fwd x) = x)
    (x₀ : α) (act : β → β) :
    (comp (act (fwd x₀)) ∈ D ∧ fwd (comp (act (fwd x₀))) = act (fwd x₀)) ↔
      act (fwd x₀) ∈ fwd '' D :=
  compensating_reset_inverse_iff_in_causal_image hleft (act (fwd x₀))

end LineageRelativeRollback

/-! ## Section 3: The 3-Way Separation Theorem & `DynamicRDTQuotientEquivalence` Bridge -/

section ThreeWaySeparation

/-- RELIC `CF-07` Four-Ancestry provenance tuple (`subject`, `construction`, `referent`, `evidence`). -/
structure FourAncestry (Subj Constr Ref Evid : Type*) where
  subject : Subj
  construction : Constr
  referent : Ref
  evidence : Evid
  deriving DecidableEq

/-- Full system state combining countervailing signed memory (`B1.C5`) and four-ancestry provenance. -/
structure ProvenanceMemoryState (Subj Constr Ref Evid : Type*) where
  mem : SignedMemoryState
  anc : FourAncestry Subj Constr Ref Evid

def stepDoctrine (Step : Type) : OutcomeDoctrine.{0} where
  Color := Unit
  Generator := fun _ => Step
  LiveTag := fun _ => Unit
  target := fun _ _ => ()
  LiveLabel := fun _ _ => Unit
  NonliveTag := fun _ => PEmpty
  NonlivePayload := fun _ t => PEmpty.elim t
  hasExclusion := fun _ => false

def stepRoster (Step : Type) : GeneratorRoster (stepDoctrine Step) where
  Admitted := fun _ => True

def netObservation (Step : Type) : ObservationDoctrine.{0, 0} (stepDoctrine Step) where
  Name := fun _ => Unit
  Value := fun _ => ℝ

/-- Provenance-bearing deterministic system whose observable and transition law depend only on `C_eff`. -/
def provenanceMemorySystem
    (Step Subj Constr Ref Evid : Type)
    (stepNet : ℝ → Step → ℝ) :
    DeterministicSystem.{0, 0, 0} (stepDoctrine Step) (stepRoster Step) (netObservation Step) where
  State := fun _ => ProvenanceMemoryState Subj Constr Ref Evid
  observe := fun _ s => s.mem.net
  evaluate := fun a s =>
    OutcomeDoctrine.Outcome.live () ()
      { mem := ⟨stepNet s.mem.net a.1, 0, 0⟩, anc := s.anc }

/-- Pure net-only reference system (discarding signed memory decomposition and all four ancestries). -/
def pureNetSystem (Step : Type) (stepNet : ℝ → Step → ℝ) :
    DeterministicSystem.{0, 0, 0} (stepDoctrine Step) (stepRoster Step) (netObservation Step) where
  State := fun _ => ℝ
  observe := fun _ r => r
  evaluate := fun a r => OutcomeDoctrine.Outcome.live () () (stepNet r a.1)

/-- Canonical net-projection morphism from `provenanceMemorySystem` onto `pureNetSystem`. -/
def netProjectionHom
    (Step Subj Constr Ref Evid : Type)
    (stepNet : ℝ → Step → ℝ) :
    Hom (provenanceMemorySystem Step Subj Constr Ref Evid stepNet) (pureNetSystem Step stepNet) where
  toState := fun _ s => s.mem.net
  observe_naturality := fun _ _ => rfl
  evaluate_naturality := fun _ _ => by
    simp [provenanceMemorySystem, pureNetSystem, OutcomeDoctrine.Outcome.map_live,
      SignedMemoryState.net]

/-- **Crystallization Blindness Theorem:**
Equal net `C_eff` implies identical present observation, `FutureEquivalent`, and identical
`CrystalState`, collapsing both signed opposition and four-ancestry provenance. -/
theorem provenanceSystem_crystal_eq_of_net_eq
    {Step Subj Constr Ref Evid : Type}
    {stepNet : ℝ → Step → ℝ}
    {s₁ s₂ : ProvenanceMemoryState Subj Constr Ref Evid}
    (hnet : s₁.mem.net = s₂.mem.net) :
    let X := provenanceMemorySystem Step Subj Constr Ref Evid stepNet
    X.observe (c := ()) () s₁ = X.observe (c := ()) () s₂ ∧
    FutureEquivalent X () s₁ s₂ ∧
    crystalQuotient X () s₁ = crystalQuotient X () s₂ := by
  intro X
  let hproj := netProjectionHom Step Subj Constr Ref Evid stepNet
  have hsig : completeSignature X () s₁ = completeSignature X () s₂ := by
    rw [← completeSignature_naturality hproj () s₁, ← completeSignature_naturality hproj () s₂]
    exact congrArg (completeSignature (pureNetSystem Step stepNet) ()) hnet
  have hfe := (futureEquivalent_iff_completeSignature_eq (X := X) () s₁ s₂).mpr hsig
  exact ⟨hnet, hfe, (crystalQuotient_eq_iff X () s₁ s₂).mpr hfe⟩

/-- **Cross-Lineage Dynamical RDT Equivalence (`SameDynamicRDT`).** -/
theorem provenanceSystem_sameDynamicRDT
    {Step Subj₁ Constr₁ Ref₁ Evid₁ Subj₂ Constr₂ Ref₂ Evid₂ : Type}
    (stepNet : ℝ → Step → ℝ)
    (a₁ : FourAncestry Subj₁ Constr₁ Ref₁ Evid₁)
    (a₂ : FourAncestry Subj₂ Constr₂ Ref₂ Evid₂) :
    SameDynamicRDT
      (provenanceMemorySystem Step Subj₁ Constr₁ Ref₁ Evid₁ stepNet)
      (provenanceMemorySystem Step Subj₂ Constr₂ Ref₂ Evid₂ stepNet) := by
  let X₁ := provenanceMemorySystem Step Subj₁ Constr₁ Ref₁ Evid₁ stepNet
  let X₂ := provenanceMemorySystem Step Subj₂ Constr₂ Ref₂ Evid₂ stepNet
  let P := pureNetSystem Step stepNet
  let h1 := netProjectionHom Step Subj₁ Constr₁ Ref₁ Evid₁ stepNet
  let h2 := netProjectionHom Step Subj₂ Constr₂ Ref₂ Evid₂ stepNet
  refine (signature_range_iff_crystal_iso X₁ X₂).mpr fun c => ?_
  cases c; ext sig
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨⟨s.mem.net, 0, 0⟩, a₂⟩, ?_⟩
    rw [← completeSignature_naturality h2 () _, ← completeSignature_naturality h1 () s]
    exact congrArg (completeSignature P ()) (by show s.mem.net + 0 - 0 = s.mem.net; ring)
  · rintro ⟨s, rfl⟩
    refine ⟨⟨⟨s.mem.net, 0, 0⟩, a₁⟩, ?_⟩
    rw [← completeSignature_naturality h1 () _, ← completeSignature_naturality h2 () s]
    exact congrArg (completeSignature P ()) (by show s.mem.net + 0 - 0 = s.mem.net; ring)

def deployAuthorized {Subj Constr Ref Evid : Type}
    (subj : Subj) (L_auth : Constr) (ref : Ref) (evid : Evid)
    (m : SignedMemoryState) : ProvenanceMemoryState Subj Constr Ref Evid :=
  ⟨m, ⟨subj, L_auth, ref, evid⟩⟩

def rollbackMem {Subj Constr Ref Evid : Type}
    (s : ProvenanceMemoryState Subj Constr Ref Evid) : SignedMemoryState :=
  s.mem

/-- **The 3-Way Separation Theorem:**
Exhibits `s_clean`, `s_opposed`, `s_replaced` sharing identical present observation and identical
`CrystalState`, yet pairwise strictly separated by signed opposition (`κ`, `ε`-flip) and
construction/ownership lineage (rollback invertibility). -/
theorem three_way_separation_theorem
    {Step Subj Constr Ref Evid : Type}
    (stepNet : ℝ → Step → ℝ)
    {base c ε : ℝ} (hbase : 0 < base) (hc : 0 < c)
    (hε_lo : base / (base + 2 * c) < ε) (hε_hi : ε < 1)
    (subj : Subj) {L_auth L_rogue : Constr} (hL : L_auth ≠ L_rogue)
    (ref : Ref) (evid : Evid) :
    let X := provenanceMemorySystem Step Subj Constr Ref Evid stepNet
    let fwd := deployAuthorized subj L_auth ref evid
    let s_clean : ProvenanceMemoryState Subj Constr Ref Evid :=
      ⟨cleanMemory base, ⟨subj, L_auth, ref, evid⟩⟩
    let s_opposed : ProvenanceMemoryState Subj Constr Ref Evid :=
      ⟨opposedMemory base c, ⟨subj, L_auth, ref, evid⟩⟩
    let s_replaced : ProvenanceMemoryState Subj Constr Ref Evid :=
      ⟨cleanMemory base, ⟨subj, L_rogue, ref, evid⟩⟩
    (X.observe (c := ()) () s_clean = base ∧
      X.observe (c := ()) () s_opposed = base ∧
      X.observe (c := ()) () s_replaced = base) ∧
    (crystalQuotient X () s_clean = crystalQuotient X () s_opposed ∧
      crystalQuotient X () s_clean = crystalQuotient X () s_replaced) ∧
    (s_clean.anc = s_opposed.anc ∧
      s_opposed ∈ fwd '' Set.univ ∧
      fwd (rollbackMem s_opposed) = s_opposed ∧
      kappa Finset.univ s_clean.mem.fan < kappa Finset.univ s_opposed.mem.fan ∧
      (∀ δ : Fin 3 → ℝ, AdmissibleRel Finset.univ s_clean.mem.fan ε δ →
        0 < fanMargin Finset.univ (fun i => s_clean.mem.fan i + δ i)) ∧
      (AdmissibleRel Finset.univ s_opposed.mem.fan ε (adversarialPert s_opposed.mem.fan ε) ∧
        fanMargin Finset.univ (fun i => s_opposed.mem.fan i + adversarialPert s_opposed.mem.fan ε i) < 0)) ∧
    (s_clean.mem = s_replaced.mem ∧
      s_clean ∈ fwd '' Set.univ ∧
      s_replaced ∉ fwd '' Set.univ ∧
      fwd (rollbackMem s_clean) = s_clean ∧
      fwd (rollbackMem s_replaced) ≠ s_replaced) := by
  intro X fwd s_clean s_opposed s_replaced
  have hcryst_co := provenanceSystem_crystal_eq_of_net_eq (stepNet := stepNet)
    (show s_clean.mem.net = s_opposed.mem.net by simp [s_clean, s_opposed, cleanMemory, opposedMemory, SignedMemoryState.net])
  have hcryst_cr := provenanceSystem_crystal_eq_of_net_eq (stepNet := stepNet)
    (show s_clean.mem.net = s_replaced.mem.net by simp [s_clean, s_replaced, cleanMemory, SignedMemoryState.net])
  have hfrag := balanced_opposition_fragility_window hbase hc hε_lo hε_hi
  have hclean_in : s_clean ∈ fwd '' Set.univ := ⟨cleanMemory base, trivial, rfl⟩
  have hopp_in : s_opposed ∈ fwd '' Set.univ := ⟨opposedMemory base c, trivial, rfl⟩
  have hrep_out : s_replaced ∉ fwd '' Set.univ := fun ⟨_, _, hEq⟩ => hL (congrArg (·.anc.construction) hEq)
  have hleft : ∀ m ∈ (Set.univ : Set SignedMemoryState), rollbackMem (fwd m) = m := fun _ _ => rfl
  refine ⟨⟨by simp [X, provenanceMemorySystem, s_clean, cleanMemory, SignedMemoryState.net],
      by simp [X, provenanceMemorySystem, s_opposed, opposedMemory, SignedMemoryState.net],
      by simp [X, provenanceMemorySystem, s_replaced, cleanMemory, SignedMemoryState.net]⟩,
    ⟨hcryst_co.2.2, hcryst_cr.2.2⟩,
    ⟨rfl, hopp_in, ((compensating_reset_inverse_iff_in_causal_image hleft s_opposed).mpr hopp_in).2,
      hfrag.2.2.2.1, hfrag.2.2.2.2.2.2.1, hfrag.2.2.2.2.2.2.2⟩,
    ⟨rfl, hclean_in, hrep_out,
      ((compensating_reset_inverse_iff_in_causal_image hleft s_clean).mpr hclean_in).2,
      fun hEq => hrep_out ((compensating_reset_inverse_iff_in_causal_image hleft s_replaced).mp ⟨trivial, hEq⟩)⟩⟩

/-- No certificate factoring through `CrystalState` can separate `s_clean`, `s_opposed`, or `s_replaced`. -/
theorem no_crystal_factoring_certificate_separates_three_way
    {Step Subj Constr Ref Evid Verdict : Type}
    (stepNet : ℝ → Step → ℝ)
    (base c : ℝ) (subj : Subj) (L_auth L_rogue : Constr) (ref : Ref) (evid : Evid)
    (cert : ProvenanceMemoryState Subj Constr Ref Evid → Verdict)
    (hfac : ∃ f : CrystalState (provenanceMemorySystem Step Subj Constr Ref Evid stepNet) () → Verdict,
      ∀ s, cert s = f (crystalQuotient (provenanceMemorySystem Step Subj Constr Ref Evid stepNet) () s)) :
    let s_clean : ProvenanceMemoryState Subj Constr Ref Evid :=
      ⟨cleanMemory base, ⟨subj, L_auth, ref, evid⟩⟩
    let s_opposed : ProvenanceMemoryState Subj Constr Ref Evid :=
      ⟨opposedMemory base c, ⟨subj, L_auth, ref, evid⟩⟩
    let s_replaced : ProvenanceMemoryState Subj Constr Ref Evid :=
      ⟨cleanMemory base, ⟨subj, L_rogue, ref, evid⟩⟩
    cert s_clean = cert s_opposed ∧ cert s_clean = cert s_replaced := by
  intro s_clean s_opposed s_replaced
  rcases hfac with ⟨f, hf⟩
  have h1 := (provenanceSystem_crystal_eq_of_net_eq (stepNet := stepNet)
    (show s_clean.mem.net = s_opposed.mem.net by simp [s_clean, s_opposed, cleanMemory, opposedMemory, SignedMemoryState.net])).2.2
  have h2 := (provenanceSystem_crystal_eq_of_net_eq (stepNet := stepNet)
    (show s_clean.mem.net = s_replaced.mem.net by simp [s_clean, s_replaced, cleanMemory, SignedMemoryState.net])).2.2
  exact ⟨by rw [hf, hf, h1], by rw [hf, hf, h2]⟩

/-- **Restart-Replay State-Sufficiency Criterion:**
`V : Pub × Mem → Verdict` factors through `Pub` iff varying transient memory `Mem` leaves `V` invariant. -/
theorem restart_replay_sufficiency_iff
    {Pub Mem Verdict : Type*} [Nonempty Mem] (V : Pub × Mem → Verdict) :
    (∃ V_pub : Pub → Verdict, ∀ p m, V (p, m) = V_pub p) ↔
      (∀ p m₁ m₂, V (p, m₁) = V (p, m₂)) :=
  ⟨fun ⟨V_pub, hV⟩ p m₁ m₂ => by rw [hV, hV],
    fun hinv => let ⟨m₀⟩ := ‹Nonempty Mem›; ⟨fun p => V (p, m₀), fun p m => hinv p m m₀⟩⟩

end ThreeWaySeparation

end Relic.CausalProvenanceTrustQuotient
