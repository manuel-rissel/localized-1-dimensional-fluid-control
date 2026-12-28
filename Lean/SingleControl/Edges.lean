module
public import SingleControl.Interchange

/-! # From the rectangle construction to the grid approximation -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory Grid

open scoped Classical

variable {Ω Γ : Set Plane} {I : Type} [DecidableEq I]

/-- The a.e. clause permits any consistent labelling convention on grid lines. -/
def Neighbours (Ω : Set Plane) (c : Plane → Option I) (i j : I) : Prop :=
  ∃ B : Box, B.rect ⊆ Ω ∧
    ∀ᵐ x ∂volume.restrict Ω,
      (if x ∈ B.rect then c (B.o+B.o-x) else c x) = (c x).map (Equiv.swap i j)

theorem edge (dom : Domain Ω Γ) {c : Plane → Option I} {i j : I}
    (h : Neighbours Ω c i j) :
    Motion (volume.restrict Ω) (motions Ω) c (Equiv.swap i j) := by
  classical
  intro ε he
  obtain ⟨B,hB,hc⟩ := h
  obtain ⟨f,hf,hp,E,hE,hm,h⟩ := B.reflect dom hB he
  obtain ⟨N,hN,hn,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  refine ⟨f,hf,hp,E ∪ N,hE.union hn,?_,?_⟩
  · refine (measureReal_union_le _ _).trans_lt ?_
    simpa [measureReal_def,hz] using hm
  intro x hx
  have heq : (if x ∈ B.rect then c (B.o+B.o-x) else c x) = (c x).map (Equiv.swap i j) :=
    not_not.mp fun h' => hx (Or.inr (hN (show x ∈ _ from h')))
  have hx' := h x (fun h' => hx (Or.inl h'))
  rw [← heq]
  by_cases hr : x ∈ B.rect
  · simp [hr,hx'.2 hr]
  · simp [hr,hx'.1 hr]

theorem refinements (dom : Domain Ω Γ) {v : ℝ} {a : Plane → Option I}
    (h : ∀ N : ℕ, 0 < N → ∃ c : Plane → Option (I × Fin (N^2)),
      coarse c = a ∧ EqualSlots (volume.restrict Ω) v c ∧
      ∀ i j, Relation.ReflTransGen (Neighbours Ω c) i j) :
    Refinements (volume.restrict Ω) (motions Ω) v a := by
  intro N hn
  obtain ⟨c,hc,he,hr⟩ := h N hn
  exact ⟨c,hc,he,Neighbours Ω c,hr,fun _ _ h => edge dom h⟩

end SingleControl.Hamilton
