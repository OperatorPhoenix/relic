import Mathlib
import Relic.CausalProvenanceTrustQuotient.SignedMemoryAndLineage
import Relic.CausalProvenanceTrustQuotient.DynamicalTrustSignature

/-!
# Causal Provenance — QIF `g`-Vulnerability Privacy Optimality, Uniqueness & 3-Axis Necessity

Sections 4B (Part 2) and 4C of `CausalProvenanceTrustQuotient`: universal QIF `g`-vulnerability
optimality of the Trust Signature quotient, exact strict Bayes-vulnerability uniqueness (`↔`),
scope-widening privacy loss, and unified 3-axis reliance necessity.
-/

namespace Relic.CausalProvenanceTrustQuotient

set_option autoImplicit false

open scoped BigOperators
open Finset
open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem
open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw
open Relic.Foundations.ControlFlipLaw

section QIFPrivacyAndSynthesis

variable {H V T : Type*}

/-- Expected posterior QIF `g`-vulnerability `∑_{t ∈ Im(π)} sup_{a ∈ A} ∑_{h ∈ π⁻¹(t)} w(h) g(a, h)`. -/
noncomputable def gVulnerability [Fintype H] [DecidableEq T] {A : Type*} [Fintype A] [Nonempty A]
    (w : H → ℝ) (g : A → H → ℝ) (π : H → T) : ℝ :=
  ∑ t ∈ Finset.univ.image π,
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : A => ∑ h ∈ Finset.univ.filter (fun h' => π h' = t), w h * g a h)

private theorem sup'_sum_le_sum_sup' {ι A : Type*} [Fintype A] [Nonempty A]
    (s : Finset ι) (f : ι → A → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun a => ∑ t ∈ s, f t a) ≤
      ∑ t ∈ s, Finset.univ.sup' Finset.univ_nonempty (fun a => f t a) :=
  (Finset.sup'_le_iff _ _).mpr fun a _ =>
    Finset.sum_le_sum fun t _ => Finset.le_sup' (fun b => f t b) (Finset.mem_univ a)

/-- Shared image-partition identity: for any sound disclosure `π` refining `R`, summing any
function `F : T → ℝ` over `Im(π)` equals grouping `Im(π)` by its induced `R`-value. -/
private theorem sum_image_partition [Fintype H] [DecidableEq T] [DecidableEq V]
    {R : H → V} {π : H → T} (hsound : IsSoundDisclosure R π) (F : T → ℝ) :
    ∑ v ∈ Finset.univ.image R,
      ∑ t ∈ (Finset.univ.image π).filter (fun t => ∃ h, π h = t ∧ R h = v), F t =
    ∑ t ∈ Finset.univ.image π, F t := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1; ext t
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ht, _⟩ => ht, fun ⟨h, hr⟩ => hr ▸ ⟨R h, ⟨h, rfl⟩, ⟨h, rfl⟩, ⟨h, rfl, rfl⟩⟩⟩
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_filter] at ht₁ ht₂
    rcases ht₁.2 with ⟨h₁, hπ₁, hR₁⟩; rcases ht₂.2 with ⟨h₂, hπ₂, hR₂⟩
    exact hne (hR₁.symm.trans ((hsound h₁ h₂ (hπ₁.trans hπ₂.symm)).trans hR₂))

/-- **Universal QIF `g`-Vulnerability Privacy Optimality Theorem:**
The Trust Signature quotient simultaneously minimizes expected posterior `g`-vulnerability across
every prior `w`, every finite adversary action set `A`, and every gain function `g`. -/
theorem trustSig_minimizes_g_vulnerability
    [Fintype H] [DecidableEq T] [DecidableEq V] {A : Type*} [Fintype A] [Nonempty A]
    (w : H → ℝ) (g : A → H → ℝ)
    {R : H → V} {π : H → T} (hsound : IsSoundDisclosure R π) :
    gVulnerability w g R ≤ gVulnerability w g π := by
  classical
  unfold gVulnerability
  let F : T → ℝ := fun t =>
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : A => ∑ h ∈ Finset.univ.filter (fun h' => π h' = t), w h * g a h)
  have hpart : ∀ v ∈ Finset.univ.image R,
      Finset.univ.sup' Finset.univ_nonempty
        (fun a : A => ∑ h ∈ Finset.univ.filter (fun h' => R h' = v), w h * g a h) ≤
      ∑ t ∈ (Finset.univ.image π).filter (fun t => ∃ h, π h = t ∧ R h = v), F t := by
    intro v _
    let T_v := (Finset.univ.image π).filter (fun t => ∃ h, π h = t ∧ R h = v)
    have hsum_eq : ∀ a : A,
        (∑ h ∈ Finset.univ.filter (fun h' => R h' = v), w h * g a h) =
        ∑ t ∈ T_v, ∑ h ∈ Finset.univ.filter (fun h' => π h' = t), w h * g a h := fun a => by
      rw [← Finset.sum_biUnion]
      · congr 1; ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, T_v, Finset.mem_image]
        exact ⟨fun hR => ⟨π h, ⟨⟨h, rfl⟩, ⟨h, rfl, hR⟩⟩, rfl⟩,
          fun ⟨_, ⟨_, ⟨h₀, hπ₀, hR₀⟩⟩, hπh⟩ => hR₀ ▸ hsound h h₀ (hπh.trans hπ₀.symm)⟩
      · intro t₁ _ t₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro h h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (h₁.symm.trans h₂)
    calc
      Finset.univ.sup' Finset.univ_nonempty
          (fun a : A => ∑ h ∈ Finset.univ.filter (fun h' => R h' = v), w h * g a h)
        = Finset.univ.sup' Finset.univ_nonempty
            (fun a : A => ∑ t ∈ T_v, ∑ h ∈ Finset.univ.filter (fun h' => π h' = t), w h * g a h) := by
          congr 1; funext a; exact hsum_eq a
      _ ≤ ∑ t ∈ T_v, F t := sup'_sum_le_sum_sup' T_v _
  exact (Finset.sum_le_sum hpart).trans_eq (sum_image_partition hsound F)

/-- Exact Bayes vulnerability `V_1(w, π)` (`g(a, h) = 1_{a = h}`). -/
noncomputable def bayesVulnerability [Fintype H] [DecidableEq H] [Nonempty H] [DecidableEq T]
    (w : H → ℝ) (π : H → T) : ℝ :=
  gVulnerability w (fun a h => if a = h then (1 : ℝ) else 0) π

/-- Closed-form fiber-maximum identity for `bayesVulnerability`. -/
theorem bayesVulnerability_eq_sum_fiber_sup [Fintype H] [DecidableEq H] [Nonempty H] [DecidableEq T]
    (w : H → ℝ) (π : H → T) :
    bayesVulnerability w π =
      ∑ t ∈ Finset.univ.image π,
        Finset.univ.sup' Finset.univ_nonempty
          (fun a : H => if π a = t then w a else 0) := by
  unfold bayesVulnerability gVulnerability
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1; funext a
  by_cases ha : π a = t
  · rw [if_pos ha, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro hnot; exact absurd (by simp [ha]) hnot
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp [show a ≠ b from fun hEq => ha (hEq ▸ hb)]

/-- **Exact Strict Bayes-Vulnerability Penalty & Uniqueness Theorem (`↔`):**
Under any strictly positive prior `w`, a sound channel `π` achieves the minimum Bayes vulnerability
iff `π` induces the exact same partition as `R`. -/
theorem bayes_vulnerability_eq_iff_same_partition
    [Fintype H] [DecidableEq H] [Nonempty H] [DecidableEq T] [DecidableEq V]
    {w : H → ℝ} (hw : ∀ h, 0 < w h)
    {R : H → V} {π : H → T} (hsound : IsSoundDisclosure R π) :
    bayesVulnerability w R = bayesVulnerability w π ↔
      (∀ h₁ h₂ : H, R h₁ = R h₂ ↔ π h₁ = π h₂) := by
  classical
  refine ⟨fun hEq h₁ h₂ => ⟨fun hR => ?_, hsound h₁ h₂⟩, fun hsame =>
    le_antisymm (trustSig_minimizes_g_vulnerability w _ hsound)
      (trustSig_minimizes_g_vulnerability w _ fun h₁ h₂ hR => (hsame h₁ h₂).mp hR)⟩
  by_contra hπ_ne
  let fR : V → ℝ := fun v => Finset.univ.sup' Finset.univ_nonempty (fun a : H => if R a = v then w a else 0)
  let fπ : T → ℝ := fun t => Finset.univ.sup' Finset.univ_nonempty (fun a : H => if π a = t then w a else 0)
  let T_of : V → Finset T := fun v => (Finset.univ.image π).filter (fun t => ∃ h, π h = t ∧ R h = v)
  have hfπ_nn : ∀ t : T, 0 ≤ fπ t := fun t =>
    le_trans (by split_ifs; exact (hw h₁).le; exact le_rfl)
      (Finset.le_sup' (fun b : H => if π b = t then w b else 0) (Finset.mem_univ h₁))
  have hw_le_fπ : ∀ a : H, w a ≤ fπ (π a) := fun a => by
    simpa only [↓reduceIte] using
      Finset.le_sup' (fun b : H => if π b = π a then w b else 0) (Finset.mem_univ a)
  have hle_all : ∀ v ∈ Finset.univ.image R, fR v ≤ ∑ t ∈ T_of v, fπ t := fun v _ => by
    rw [Finset.sup'_le_iff]; intro a _
    by_cases ha : R a = v
    · rw [if_pos ha]
      have htmem : π a ∈ T_of v :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem π (Finset.mem_univ a), a, rfl, ha⟩
      exact (hw_le_fπ a).trans (Finset.single_le_sum (fun t _ => hfπ_nn t) htmem)
    · rw [if_neg ha]; exact Finset.sum_nonneg fun t _ => hfπ_nn t
  have hlt_v0 : fR (R h₁) < ∑ t ∈ T_of (R h₁), fπ t := by
    obtain ⟨aMax, _, haMax_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : H => if R a = R h₁ then w a else 0)
    have hpos_fR : 0 < fR (R h₁) := lt_of_lt_of_le (hw h₁)
      (by simpa only [↓reduceIte] using
        Finset.le_sup' (fun b : H => if R b = R h₁ then w b else 0) (Finset.mem_univ h₁))
    have haMax_in : R aMax = R h₁ := by
      by_contra hne; rw [if_neg hne] at haMax_eq; linarith
    have hwaMax_eq : fR (R h₁) = w aMax := by dsimp only [fR]; rw [haMax_eq, if_pos haMax_in]
    obtain ⟨h_oth, hR_oth, hπ_oth⟩ : ∃ h_other : H, R h_other = R h₁ ∧ π h_other ≠ π aMax := by
      by_cases h1 : π h₁ = π aMax
      · exact ⟨h₂, hR.symm, fun h2 => hπ_ne (h1.trans h2.symm)⟩
      · exact ⟨h₁, rfl, h1⟩
    have hsub : ({π aMax, π h_oth} : Finset T) ⊆ T_of (R h₁) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem π (Finset.mem_univ aMax), aMax, rfl, haMax_in⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem π (Finset.mem_univ h_oth), h_oth, rfl, hR_oth⟩
    have hpair : fπ (π aMax) + fπ (π h_oth) ≤ ∑ t ∈ T_of (R h₁), fπ t := by
      rw [← Finset.sum_pair (Ne.symm hπ_oth)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hfπ_nn t
    linarith [hw_le_fπ aMax, lt_of_lt_of_le (hw h_oth) (hw_le_fπ h_oth)]
  have hsum_strict := Finset.sum_lt_sum hle_all ⟨R h₁, Finset.mem_image_of_mem R (Finset.mem_univ h₁), hlt_v0⟩
  rw [bayesVulnerability_eq_sum_fiber_sup w R, bayesVulnerability_eq_sum_fiber_sup w π,
    ← sum_image_partition hsound fπ] at hEq
  linarith

/-- **Scope-Widening Privacy Tradeoff:**
Widening `R₁` to `(R₁, R₂)` monotonically increases `g`-vulnerability and strictly increases
Bayes vulnerability whenever `R₂` splits any `R₁`-equivalent pair under a positive prior. -/
theorem scope_widening_privacy_loss
    [Fintype H] [DecidableEq H] [Nonempty H] [DecidableEq V] {V₂ : Type*} [DecidableEq V₂]
    {w : H → ℝ} (hw : ∀ h, 0 < w h)
    {A : Type*} [Fintype A] [Nonempty A] (g : A → H → ℝ)
    (R₁ : H → V) (R₂ : H → V₂) :
    let R₁₂ : H → V × V₂ := fun h => (R₁ h, R₂ h)
    gVulnerability w g R₁ ≤ gVulnerability w g R₁₂ ∧
    ((∃ h₁ h₂ : H, R₁ h₁ = R₁ h₂ ∧ R₂ h₁ ≠ R₂ h₂) →
      bayesVulnerability w R₁ < bayesVulnerability w R₁₂) := by
  intro R₁₂
  have hsound : IsSoundDisclosure R₁ R₁₂ := fun _ _ h => congrArg Prod.fst h
  refine ⟨trustSig_minimizes_g_vulnerability w g hsound, fun ⟨h₁, h₂, hR₁, hR₂⟩ => ?_⟩
  refine lt_of_le_of_ne (trustSig_minimizes_g_vulnerability w _ hsound) fun hEq => ?_
  exact hR₂ (congrArg Prod.snd (((bayes_vulnerability_eq_iff_same_partition hw hsound).mp hEq h₁ h₂).mp hR₁))

/-- **Unified 3-Axis Reliance Necessity Theorem:**
No channel factoring through `CrystalState` alone, `(CrystalState, κ)` alone, or
`(CrystalState, Ownership)` alone is sound for composite reliance `R_comp`. -/
theorem composite_reliance_requires_all_three_axes
    {Step Subj Constr Ref Evid : Type}
    (stepNet : ℝ → Step → ℝ)
    {base c ε : ℝ} (hbase : 0 < base) (hc : 0 < c)
    (hε_lo : base / (base + 2 * c) < ε) (hε_hi : ε < 1)
    (subj : Subj) {L_auth L_rogue : Constr} (hL : L_auth ≠ L_rogue)
    (ref : Ref) (evid : Evid) :
    let X := provenanceMemorySystem Step Subj Constr Ref Evid stepNet
    let fwd := deployAuthorized subj L_auth ref evid
    let R_comp : ProvenanceMemoryState Subj Constr Ref Evid → Prop := fun s =>
      0 < s.mem.net ∧ ε < flipRadius Finset.univ s.mem.fan ∧ s ∈ fwd '' Set.univ
    let ch_crystal : ProvenanceMemoryState Subj Constr Ref Evid → CrystalState X () :=
      crystalQuotient X ()
    let ch_cryst_kappa : ProvenanceMemoryState Subj Constr Ref Evid → CrystalState X () × ℝ :=
      fun s => (crystalQuotient X () s, kappa Finset.univ s.mem.fan)
    let ch_cryst_own : ProvenanceMemoryState Subj Constr Ref Evid → CrystalState X () × Prop :=
      fun s => (crystalQuotient X () s, s ∈ fwd '' Set.univ)
    ¬ IsSoundDisclosure R_comp ch_crystal ∧
    ¬ IsSoundDisclosure R_comp ch_cryst_kappa ∧
    ¬ IsSoundDisclosure R_comp ch_cryst_own := by
  intro X fwd R_comp ch_crystal ch_cryst_kappa ch_cryst_own
  let s_clean : ProvenanceMemoryState Subj Constr Ref Evid :=
    ⟨cleanMemory base, ⟨subj, L_auth, ref, evid⟩⟩
  let s_opposed : ProvenanceMemoryState Subj Constr Ref Evid :=
    ⟨opposedMemory base c, ⟨subj, L_auth, ref, evid⟩⟩
  let s_replaced : ProvenanceMemoryState Subj Constr Ref Evid :=
    ⟨cleanMemory base, ⟨subj, L_rogue, ref, evid⟩⟩
  have hsep := three_way_separation_theorem stepNet hbase hc hε_lo hε_hi subj hL ref evid
  have hfrag := balanced_opposition_fragility_window hbase hc hε_lo hε_hi
  have hR_clean : R_comp s_clean :=
    ⟨by simpa [s_clean, cleanMemory, SignedMemoryState.net] using hbase,
      by rw [hfrag.2.2.2.2.1]; exact hε_hi, hsep.2.2.2.2.1⟩
  have hR_opposed : ¬ R_comp s_opposed := fun ⟨_, hrad, _⟩ => by
    have := hfrag.2.2.2.2.2.1; linarith
  have hR_replaced : ¬ R_comp s_replaced := fun ⟨_, _, hin⟩ => hsep.2.2.2.2.2.1 hin
  refine ⟨fun hs => hR_opposed ((hs s_clean s_opposed hsep.2.1.1) ▸ hR_clean),
    fun hs => hR_replaced ((hs s_clean s_replaced (by
      simp only [ch_cryst_kappa, Prod.mk.injEq]; exact ⟨hsep.2.1.2, by rw [hsep.2.2.2.1]⟩)) ▸ hR_clean),
    fun hs => hR_opposed ((hs s_clean s_opposed (by
      simp only [ch_cryst_own, Prod.mk.injEq]
      exact ⟨hsep.2.1.1, propext ⟨fun _ => hsep.2.2.1.2.1, fun _ => hsep.2.2.2.2.1⟩⟩)) ▸ hR_clean)⟩

end QIFPrivacyAndSynthesis

end Relic.CausalProvenanceTrustQuotient
