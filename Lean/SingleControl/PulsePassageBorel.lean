module
public import SingleControl.PulsePassageMotion

/-! # A partial motion specified only on its survivor set -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.PartialMotion
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian

variable {A S : Set Plane} {B h ρ : ℝ}

open scoped Classical in
def cover (f : S → Plane) (x : Plane) := if hx : x ∈ S then f ⟨x,hx⟩ else x

theorem cover_on (f : S → Plane) (x : S) : cover f x = f x :=
  dite_eq_left x.property

theorem image_cover (f : S → Plane) : cover f '' S = range f := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,(cover_on f ⟨y,hy⟩).symm⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,y.property,cover_on f y⟩

theorem cover_area (f : S → Plane) (hs : MeasurableSet S)
    (hf : MeasurePreserving f (volume.comap ((↑) : S → Plane)) (volume.restrict (range f))) :
    MeasurePreserving (cover f) (volume.restrict S) (volume.restrict (cover f '' S)) := by
  classical
  have hm : Measurable (cover f) :=
    hf.measurable.dite (g := fun x : (Sᶜ : Set Plane) => (x : Plane)) measurable_subtype_coe hs
  refine ⟨hm,?_⟩
  rw [image_cover,← map_comap_subtype_coe hs volume,
    Measure.map_map hm measurable_subtype_coe,
    show cover f ∘ ((↑) : S → Plane) = f from funext (cover_on f)]
  exact hf.map_eq

/-- Extend the given Borel map by the identity off S. Neither the inverse
nor a pre-existing measurable extension of the map is part of the data. -/
def of_survivors (f : S → Plane) (hs : MeasurableSet S)
    (hi : S ⊆ interior A) (ht : range f ⊆ interior A)
    (hf : MeasurePreserving f (volume.comap ((↑) : S → Plane)) (volume.restrict (range f)))
    (he : Function.Injective f) (hd : ∀ x : S, dist (x : Plane) (f x) ≤ B*h)
    (hn : Motion.Thin (interior A) S (B*h))
    (hr : h ≤ B*ρ ∨ ∀ x : S, f x = (x : Plane)) : PartialMotion A B h ρ where
  S := S
  F := cover f
  step := by
    refine ⟨hi,by rwa [image_cover],hs,cover_area f hs hf,?_⟩
    intro x hx
    exact (congrArg (dist x) (cover_on f ⟨x,hx⟩)).trans_le (hd ⟨x,hx⟩)
  injective := by
    intro x hx y hy h
    exact congrArg Subtype.val (he ((cover_on f ⟨x,hx⟩).symm.trans
      (h.trans (cover_on f ⟨y,hy⟩))))
  thin := hn
  scale := hr.imp_right fun h₀ x hx => (cover_on f ⟨x,hx⟩).trans (h₀ ⟨x,hx⟩)

end SingleControl.ImpulseGeneral.PartialMotion
