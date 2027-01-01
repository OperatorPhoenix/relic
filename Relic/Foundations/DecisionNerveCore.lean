import Mathlib

/-!
# Decision Cell, Boundary Adjacency, and Homeomorphism Invariance Core

Pure Mathlib foundation leaf extracted for `Relic`.
-/

namespace Relic.Foundations.DecisionNerveCore

open scoped BigOperators

noncomputable section

section DecisionNerveCore

variable {X L : Type*} [TopologicalSpace X]

/-- Decision cell `C_y = {x : X | D x = y}` of a classifier `D : X → L`. -/
def DecisionCell (D : X → L) (y : L) : Set X :=
  {x : X | D x = y}

/-- Whether label `y` is actually realized anywhere on `X`. -/
def LabelOccurs (D : X → L) (y : L) : Prop :=
  (DecisionCell D y).Nonempty

/-- Boundary adjacency nerve edge between labels `y₁` and `y₂`: their closed decision cells meet
(`closure C_{y₁} ∩ closure C_{y₂} ≠ ∅`). -/
def BoundaryAdjacent (D : X → L) (y₁ y₂ : L) : Prop :=
  (closure (DecisionCell D y₁) ∩ closure (DecisionCell D y₂)).Nonempty

/-- Intra-cell path-connectedness predicate: `x₁` and `x₂` are joined by a continuous path lying
entirely inside `DecisionCell D y`. -/
def CellJoined (D : X → L) (y : L) (x₁ x₂ : X) : Prop :=
  JoinedIn (DecisionCell D y) x₁ x₂

omit [TopologicalSpace X] in
theorem mem_decisionCell_iff (D : X → L) (y : L) (x : X) :
    x ∈ DecisionCell D y ↔ D x = y :=
  Iff.rfl

omit [TopologicalSpace X] in
theorem decisionCell_disjoint (D : X → L) {y₁ y₂ : L} (hne : y₁ ≠ y₂) :
    Disjoint (DecisionCell D y₁) (DecisionCell D y₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact hne (h1.symm.trans h2)

omit [TopologicalSpace X] in
theorem decisionCell_iUnion_eq_univ (D : X → L) :
    (⋃ y : L, DecisionCell D y) = Set.univ := by
  ext x
  simp [DecisionCell]

theorem boundaryAdjacent_symm {D : X → L} {y₁ y₂ : L} (h : BoundaryAdjacent D y₁ y₂) :
    BoundaryAdjacent D y₂ y₁ := by
  unfold BoundaryAdjacent at h ⊢
  rwa [Set.inter_comm]

theorem boundaryAdjacent_refl_of_labelOccurs {D : X → L} {y : L} (h : LabelOccurs D y) :
    BoundaryAdjacent D y y := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, subset_closure hx, subset_closure hx⟩

theorem cellJoined_refl {D : X → L} {y : L} {x : X} (hx : x ∈ DecisionCell D y) :
    CellJoined D y x x :=
  JoinedIn.refl hx

theorem cellJoined_symm {D : X → L} {y : L} {x₁ x₂ : X} (h : CellJoined D y x₁ x₂) :
    CellJoined D y x₂ x₁ :=
  h.symm

theorem cellJoined_trans {D : X → L} {y : L} {x₁ x₂ x₃ : X}
    (h12 : CellJoined D y x₁ x₂) (h23 : CellJoined D y x₂ x₃) :
    CellJoined D y x₁ x₃ :=
  h12.trans h23

theorem isPathConnected_decisionCell_iff (D : X → L) (y : L) :
    IsPathConnected (DecisionCell D y) ↔
      LabelOccurs D y ∧ ∀ x₁ ∈ DecisionCell D y, ∀ x₂ ∈ DecisionCell D y, CellJoined D y x₁ x₂ := by
  constructor
  · rintro ⟨x₀, hx₀, hall⟩
    exact ⟨⟨x₀, hx₀⟩, fun x₁ hx₁ x₂ hx₂ => (hall hx₁).symm.trans (hall hx₂)⟩
  · rintro ⟨⟨x₀, hx₀⟩, hall⟩
    exact ⟨x₀, hx₀, fun x hx => hall x₀ hx₀ x hx⟩

/-- **IVT Certified Separation-Wall Disconnection Theorem:**
If a continuous scalar functional `φ : X → ℝ` strictly separates `x₁` and `x₂` (`φ x₁ < t < φ x₂`)
and the level wall `{x | φ x = t}` contains NO point of `DecisionCell D y`, then `x₁` and `x₂`
CANNOT be joined by any continuous path inside `DecisionCell D y`! -/
theorem separation_wall_disconnection (D : X → L) (y : L) (φ : X → ℝ) (hφ : Continuous φ)
    (t : ℝ) {x₁ x₂ : X} (h1 : φ x₁ < t) (h2 : t < φ x₂)
    (hwall : ∀ x : X, φ x = t → D x ≠ y) :
    ¬ CellJoined D y x₁ x₂ := by
  rintro ⟨γ, hγ⟩
  let g : ℝ → ℝ := fun s => φ (γ (Set.projIcc (0 : ℝ) 1 zero_le_one s))
  have hg_cont : Continuous g := hφ.comp (γ.continuous.comp continuous_projIcc)
  have hg0 : g 0 = φ x₁ := by
    dsimp only [g]
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by
      ext; simp [Set.projIcc]
    rw [hp0, γ.source]
  have hg1 : g 1 = φ x₂ := by
    dsimp only [g]
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by
      ext; simp [Set.projIcc]
    rw [hp1, γ.target]
  have ht_mem : t ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]
    exact ⟨h1.le, h2.le⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn ht_mem
  have hmem_cell : γ (Set.projIcc (0 : ℝ) 1 zero_le_one s) ∈ DecisionCell D y :=
    hγ (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  exact hwall (γ (Set.projIcc (0 : ℝ) 1 zero_le_one s)) hgs hmem_cell

end DecisionNerveCore

section HomeomorphismInvariance

variable {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transported decision cell under a homeomorphism `e : X ≃ₜ Y`:
`DecisionCell (D ∘ e.symm) y = e '' DecisionCell D y`. -/
theorem decisionCell_comp_symm_eq_image (e : X ≃ₜ Y) (D : X → L) (y : L) :
    DecisionCell (D ∘ e.symm) y = e '' DecisionCell D y := by
  ext z
  simp only [DecisionCell, Function.comp_apply, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro h
    exact ⟨e.symm z, h, e.apply_symm_apply z⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- Pullback decision cell under a homeomorphism `e : X ≃ₜ Y`:
`DecisionCell (D ∘ e) y = e ⁻¹' DecisionCell D y`. -/
theorem decisionCell_comp_eq_preimage (e : X ≃ₜ Y) (D : Y → L) (y : L) :
    DecisionCell (D ∘ e) y = e ⁻¹' DecisionCell D y :=
  rfl

/-- Explicit homeomorphism between corresponding decision cells under `e : X ≃ₜ Y`. -/
def decisionCell_homeomorph_equiv (e : X ≃ₜ Y) (D : X → L) (y : L) :
    DecisionCell D y ≃ₜ DecisionCell (D ∘ e.symm) y :=
  { toFun := fun p => ⟨e p.1, by simp only [DecisionCell, Function.comp_apply, Set.mem_setOf_eq,
      Homeomorph.symm_apply_apply]; exact p.2⟩
    invFun := fun q => ⟨e.symm q.1, q.2⟩
    left_inv := fun p => Subtype.ext (e.symm_apply_apply p.1)
    right_inv := fun q => Subtype.ext (e.apply_symm_apply q.1)
    continuous_toFun :=
      (e.continuous.comp continuous_subtype_val).subtype_mk (fun p => by
        simp only [DecisionCell, Function.comp_apply, Set.mem_setOf_eq,
          Homeomorph.symm_apply_apply]
        exact p.2)
    continuous_invFun :=
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun q => q.2) }

/-- Label occurrence is invariant under every homeomorphism `e : X ≃ₜ Y`. -/
theorem labelOccurs_homeomorph_iff (e : X ≃ₜ Y) (D : X → L) (y : L) :
    LabelOccurs (D ∘ e.symm) y ↔ LabelOccurs D y := by
  unfold LabelOccurs
  rw [decisionCell_comp_symm_eq_image]
  exact Set.image_nonempty

/-- **Exact Boundary-Adjacency Nerve Invariance Under Arbitrary Homeomorphisms:**
`BoundaryAdjacent (D ∘ e.symm) y₁ y₂ ↔ BoundaryAdjacent D y₁ y₂`. -/
theorem boundaryAdjacent_homeomorph_iff (e : X ≃ₜ Y) (D : X → L) (y₁ y₂ : L) :
    BoundaryAdjacent (D ∘ e.symm) y₁ y₂ ↔ BoundaryAdjacent D y₁ y₂ := by
  unfold BoundaryAdjacent
  rw [decisionCell_comp_symm_eq_image, decisionCell_comp_symm_eq_image,
    ← e.image_closure, ← e.image_closure, ← Set.image_inter e.injective]
  exact Set.image_nonempty

/-- **Exact Intra-Cell Path-Connectedness Invariance Under Arbitrary Homeomorphisms:**
`CellJoined (D ∘ e.symm) y (e x₁) (e x₂) ↔ CellJoined D y x₁ x₂`. -/
theorem cellJoined_homeomorph_iff (e : X ≃ₜ Y) (D : X → L) (y : L) (x₁ x₂ : X) :
    CellJoined (D ∘ e.symm) y (e x₁) (e x₂) ↔ CellJoined D y x₁ x₂ := by
  unfold CellJoined
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨{
      toFun := fun t => e.symm (γ t)
      continuous_toFun := e.symm.continuous.comp γ.continuous
      source' := by simp
      target' := by simp }, fun t => ?_⟩
    exact hγ t
  · rintro ⟨γ, hγ⟩
    refine ⟨γ.map e.continuous, fun t => ?_⟩
    simp only [Path.map_coe, Function.comp_apply, DecisionCell, Set.mem_setOf_eq,
      Homeomorph.symm_apply_apply]
    exact hγ t

/-- **Exact Cell Path-Connectedness Invariance Under Arbitrary Homeomorphisms:**
`IsPathConnected (DecisionCell (D ∘ e.symm) y) ↔ IsPathConnected (DecisionCell D y)`. -/
theorem isPathConnected_decisionCell_homeomorph_iff (e : X ≃ₜ Y) (D : X → L) (y : L) :
    IsPathConnected (DecisionCell (D ∘ e.symm) y) ↔ IsPathConnected (DecisionCell D y) := by
  rw [decisionCell_comp_symm_eq_image]
  constructor
  · intro h
    have hback := h.image e.symm.continuous
    have himg : e.symm '' (e '' DecisionCell D y) = DecisionCell D y := by
      ext x; simp
    rwa [himg] at hback
  · intro h
    exact h.image e.continuous

/-- **Exact Cell Disconnection Invariance Under Arbitrary Homeomorphisms.** -/
theorem disconnected_decisionCell_homeomorph_iff (e : X ≃ₜ Y) (D : X → L) (y : L) :
    (∃ z₁ ∈ DecisionCell (D ∘ e.symm) y, ∃ z₂ ∈ DecisionCell (D ∘ e.symm) y,
      ¬ CellJoined (D ∘ e.symm) y z₁ z₂) ↔
    (∃ x₁ ∈ DecisionCell D y, ∃ x₂ ∈ DecisionCell D y, ¬ CellJoined D y x₁ x₂) := by
  constructor
  · rintro ⟨z₁, hz₁, z₂, hz₂, hnot⟩
    refine ⟨e.symm z₁, hz₁, e.symm z₂, hz₂, ?_⟩
    intro hj
    have h := (cellJoined_homeomorph_iff e D y (e.symm z₁) (e.symm z₂)).mpr hj
    simp only [Homeomorph.apply_symm_apply] at h
    exact hnot h
  · rintro ⟨x₁, hx₁, x₂, hx₂, hnot⟩
    refine ⟨e x₁, by simp only [DecisionCell, Function.comp_apply, Set.mem_setOf_eq,
      Homeomorph.symm_apply_apply]; exact hx₁,
      e x₂, by simp only [DecisionCell, Function.comp_apply, Set.mem_setOf_eq,
      Homeomorph.symm_apply_apply]; exact hx₂, ?_⟩
    intro hj
    exact hnot ((cellJoined_homeomorph_iff e D y x₁ x₂).mp hj)

end HomeomorphismInvariance

end

end Relic.Foundations.DecisionNerveCore
