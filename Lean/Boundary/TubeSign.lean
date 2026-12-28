module

public import Boundary.TubeCalculus

/-!
# Sign and size of the moving exponential barrier

After factoring out the positive exponential and the amplitude, the
transport term sees only the velocity relative to the moving centre.
The same profile dominates the exterior data and is exponentially small
above its floor in the inner half of the tube.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial
open scoped InnerProductSpace

theorem tube_sign {κ η M L e r d : ℝ} {z v U : Vec} {x : Plane}
    (hk : 0 < κ) (hM : 0 ≤ M) (hL : 0 ≤ L) (he : 0 ≤ e) (_hr : 0 ≤ r)
    (hd : d = -(3+L)*r-e) (hε : 2*κ ≤ r^2) (hD : ‖U-v‖ ≤ L*‖vector x-z‖+e)
    (hx : ‖vector x-z‖ ≤ r) :
    0 ≤ tubeSpeed κ M z v r d x + ⟪gradient (tubeCap κ η M z r) x,U⟫_ℝ -
      κ * tubeLap κ M z r x := by
  have hP : -(‖vector x-z‖ * (L*‖vector x-z‖+e)) ≤ ⟪vector x-z,U-v⟫_ℝ := by
    apply neg_le.mp
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hD (norm_nonneg _)))
  have h := tube_barrier_sign (norm_nonneg _) hx hL he hP hd hε
  have hE : 0 ≤ M * tubeExp κ z r x / κ :=
    div_nonneg (mul_nonneg hM (Real.exp_pos _).le) hk.le
  refine (mul_nonneg hE h).trans_eq ?_
  rw [tubeCap_gradient,real_inner_smul_left,inner_sub_right,tubeSpeed,tubeLap]
  field_simp
  ring

theorem tube_outside {κ η M r : ℝ} {z : Vec} {x : Plane}
    (hk : 0 < κ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hx : r ≤ ‖vector x-z‖) :
    η+M ≤ tubeCap κ η M z r x := by
  apply add_le_add le_rfl
  exact le_mul_of_one_le_right hM (Real.one_le_exp_iff.mpr
    (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr hx 2)) hk.le))

theorem tube_inside {κ η M r : ℝ} {z : Vec} {x : Plane}
    (hk : 0 < κ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hx : ‖vector x-z‖ ≤ r/2) :
    tubeCap κ η M z r x ≤ η + M * Real.exp (-(3/4)*r^2/κ) := by
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ hk.le
  linarith only [(sq_le_sq₀ (norm_nonneg _) (div_nonneg hr (by norm_num))).mpr hx]

end LocalizedBoundary
