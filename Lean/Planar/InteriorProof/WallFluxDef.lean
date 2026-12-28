module

public import Planar.InteriorProof.Wall
public import Boundary.Piola

/-!
# Outward flux along an angular wall chart

The determinant pairs the physical field with the oriented tangent,
including the speed in the parameter variable.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

def WallFlux (Ω : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∀ X : Plane → Plane, ContDiff ℝ ∞ X →
    (∫ x in Ω, Green.div X x) =
      ∫ t : WallParameter, Transit.area (X (γ t.val)) (deriv γ t.val) ∂angularMeasure

end Planar.Interior
