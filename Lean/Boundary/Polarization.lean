module
public import Boundary.ModeConstruction

/-!
# Polarization of the transport identity

Fix the transporting velocity. Applying the energy cancellation to the
sum of the other two velocities leaves exactly the two mixed terms.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial
open scoped InnerProductSpace

variable {Ω : Set Plane} {K : ℝ} (l : VelocityInterpolation Ω K)

theorem convectionForm_add_middle (u v w z : X Ω) :
    convectionForm l u (v+w) z = convectionForm l u v z + convectionForm l u w z := by
  simp only [convectionForm,l.row_add_right,inner_add_right,Finset.sum_add_distrib,neg_add]

theorem convectionForm_add_right (u v w z : X Ω) :
    convectionForm l u v (w+z) = convectionForm l u v w + convectionForm l u v z := by
  simp only [convectionForm,Submodule.coe_add,PiLp.add_apply,inner_add_left,
    Finset.sum_add_distrib,neg_add]

theorem skew_of_diagonal (h : ∀ u v : X Ω, convectionForm l u v v = 0) :
    SkewTransport l := by
  intro u v w
  have he := h u (v+w)
  rw [convectionForm_add_middle,convectionForm_add_right,convectionForm_add_right,
    h u v,h u w,zero_add,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

end LocalizedBoundary
