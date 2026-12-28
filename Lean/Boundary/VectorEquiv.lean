module

public import Boundary.Equation

/-!
# Planar product and Euclidean coordinates

The chart uses product coordinates on the plane and Euclidean coordinates
on vectors. Passing from one convention to the other is linear.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary.Spatial

/-- The linear homeomorphism taking a coordinate pair to the corresponding
Euclidean vector. -/
def vectorEquiv : Plane ≃L[ℝ] Vec :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := vector
      invFun := fun v => (v 0, v 1)
      left_inv := by intro x; simp [vector]
      right_inv := by
        intro v
        ext i
        fin_cases i <;> simp [vector]
      map_add' := by
        intro x y
        simp [vector, add_smul, add_add_add_comm]
      map_smul' := by
        intro c v
        simp [vector, smul_add, smul_smul] }

theorem vectorEquiv_apply (x : Plane) : vectorEquiv x = vector x := rfl

theorem vectorEquiv_symm_apply (v : Vec) : vectorEquiv.symm v = (v 0, v 1) := rfl

end LocalizedBoundary.Spatial
