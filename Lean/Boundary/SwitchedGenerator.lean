module
public import Boundary.SwitchedGeometry

/-!
# From a classical flow to an area-preserving motion

The inverse is the map at negative time. Applying change of variables on
the whole plane gives preservation of Lebesgue measure from the spatial
Jacobian determinant.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.Switched
open Set MeasureTheory Spatial

structure Generator (X : Plane → Plane) (A : ℝ) where
  Φ : ℝ → Plane → Plane
  identity : ∀ z, Φ 0 z = z
  add : ∀ s t z, Φ (s+t) z = Φ s (Φ t z)
  joint : Differentiable ℝ (fun p : ℝ × Plane => Φ p.1 p.2)
  unit : ∀ t z, |(fderiv ℝ (Φ t) z).det| = 1
  curve : ∀ z t, HasDerivAt (fun r => Φ r z) (X (Φ t z)) t
  bounded : ∀ z, ‖X z‖ ≤ A

namespace Generator

variable {X : Plane → Plane} {A : ℝ} (g : Generator X A)

theorem spatial (t : ℝ) : Differentiable ℝ (g.Φ t) :=
  g.joint.comp ((differentiable_const t).prodMk differentiable_id)

def transform (t : ℝ) : Plane ≃ᵐ Plane :=
  ⟨⟨g.Φ t,g.Φ (-t),fun z => by rw [← g.add,neg_add_cancel,g.identity],
    fun z => by rw [← g.add,add_neg_cancel,g.identity]⟩,
    (g.spatial t).continuous.measurable,(g.spatial (-t)).continuous.measurable⟩

theorem area (t : ℝ) : MeasurePreserving (g.transform t) := by
  have h : ∀ z ∈ (univ : Set Plane),
      HasFDerivWithinAt (g.Φ t) (fderiv ℝ (g.Φ t) z) univ z :=
    fun z _ => (g.spatial t z).hasFDerivAt.hasFDerivWithinAt
  have hi : Function.Injective (g.Φ t) := (g.transform t).injective
  have hs : Function.Surjective (g.Φ t) := (g.transform t).surjective
  have he := map_withDensity_abs_det_fderiv_eq_addHaar (volume.prod volume)
    MeasurableSet.univ.nullMeasurableSet h hi.injOn
  have hw : (fun z => ENNReal.ofReal |(fderiv ℝ (g.Φ t) z).det|) = 1 := by
    funext z
    simp [g.unit]
  rw [hw,withDensity_one,image_univ,hs.range_eq,Measure.restrict_univ] at he
  exact ⟨(g.transform t).measurable,he⟩

def motion : Motion X A where
  move := g.transform
  identity := g.identity
  add := g.add
  area := g.area
  regular := g.joint.continuous
  curve := g.curve
  bounded := g.bounded

end Generator
end LocalizedBoundary.Switched
