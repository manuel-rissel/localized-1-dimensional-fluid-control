module
public import Boundary.WallPath
public import Boundary.TubeRadius

/-!
# The exponential comparison function

The centre is written in Euclidean coordinates. The variables v and d
denote the time derivatives of the centre and radius respectively.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial
open scoped InnerProductSpace

def tubeExp (κ : ℝ) (z : Vec) (r : ℝ) (x : Plane) : ℝ :=
  Real.exp ((‖vector x - z‖^2 - r^2) / κ)

def tubeCap (κ η M : ℝ) (z : Vec) (r : ℝ) (x : Plane) : ℝ :=
  η + M * tubeExp κ z r x

def tubeSpeed (κ M : ℝ) (z v : Vec) (r d : ℝ) (x : Plane) : ℝ :=
  M * tubeExp κ z r x * ((-2 * ⟪vector x - z,v⟫_ℝ - 2*r*d) / κ)

def tubeLap (κ M : ℝ) (z : Vec) (r : ℝ) (x : Plane) : ℝ :=
  M * tubeExp κ z r x * (4 / κ + 4 * ‖vector x - z‖^2 / κ^2)

end LocalizedBoundary
