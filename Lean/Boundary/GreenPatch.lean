module
public import Boundary.FirstStream
public import Boundary.SeeleyChart

/-!
# A smooth wall chart with a positive Jacobian

The inverse B sends the left half-plane to the fluid. Only the
restrictions to U and V enter the change of variables.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Set Spatial
open scoped ContDiff

structure Patch (Ω : Set Plane) where
  F : Plane → Plane
  B : Plane → Plane
  U : Set Plane
  V : Set Plane
  openU : IsOpen U
  openV : IsOpen V
  smoothF : ContDiff ℝ ∞ F
  smoothB : ContDiff ℝ ∞ B
  forward : MapsTo F U V
  back : MapsTo B V U
  left : LeftInvOn B F U
  right : LeftInvOn F B V
  sign : ∀ z ∈ V, B z ∈ Ω ↔ z.1 < 0
  wall : ∀ z ∈ V, z.1 = 0 → B z ∈ frontier Ω
  pos : ∀ z ∈ V, 0 < (fderiv ℝ B z).det

end LocalizedBoundary.Green
