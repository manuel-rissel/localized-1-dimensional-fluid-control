module

public import Boundary.TubeProfile

/-!
# Spatial derivatives of the tube profile

Differentiate the squared distance before taking the exponential. The
trace of the differential of the radial vector contributes the dimension
two, and differentiating the weight contributes the squared distance.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial
open scoped ContDiff InnerProductSpace

private theorem tubeExp_smooth (κ : ℝ) (z : Vec) (r : ℝ) :
    ContDiff ℝ ∞ (tubeExp κ z r) := by
  have h : ContDiff ℝ ∞ (fun x => vector x - z) := vectorEquiv.contDiff.sub contDiff_const
  exact (((h.norm_sq ℝ).sub contDiff_const).div_const κ).exp

theorem tubeCap_smooth (κ η M : ℝ) (z : Vec) (r : ℝ) :
    ContDiff ℝ ∞ (tubeCap κ η M z r) :=
  contDiff_const.add (contDiff_const.mul (tubeExp_smooth κ z r))

private theorem tubeExp_axis (κ : ℝ) (z : Vec) (r : ℝ) (x : Plane) (i : Fin 2) :
    fderiv ℝ (tubeExp κ z r) x (axis i) =
      tubeExp κ z r x * (2 / κ) * (vector x - z) i := by
  have h := ((((vectorEquiv.hasFDerivAt (x := x)).sub_const z).norm_sq.sub_const
    (r^2)).mul_const κ⁻¹).exp
  unfold tubeExp
  simp only [div_eq_mul_inv, ← vectorEquiv_apply]
  rw [h.fderiv]
  simp [e_axis,unit,EuclideanSpace.inner_single_right]
  ring

theorem tubeCap_gradient (κ η M : ℝ) (z : Vec) (r : ℝ) (x : Plane) :
    gradient (tubeCap κ η M z r) x =
      (M * tubeExp κ z r x * (2 / κ)) • (vector x - z) := by
  have he := (tubeExp_smooth κ z r).differentiable (by simp) x
  ext i
  have h : gradient (tubeCap κ η M z r) x i = fderiv ℝ (tubeCap κ η M z r) x (axis i) := by
    fin_cases i <;> simp [axis]
  rw [h]
  unfold tubeCap
  rw [fderiv_const_add, fderiv_const_mul he, smul_apply,tubeExp_axis,PiLp.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem tubeCap_lap (κ η M : ℝ) (z : Vec) (r : ℝ) (x : Plane) :
    divergence (gradient (tubeCap κ η M z r)) x = tubeLap κ M z r x := by
  let a (y : Plane) := M * tubeExp κ z r y * (2 / κ)
  let v (y : Plane) := vectorEquiv y - z
  have he := (tubeExp_smooth κ z r).differentiable (by simp) x
  have ha : DifferentiableAt ℝ a x := (he.const_mul M).mul_const _
  have hv : HasFDerivAt v vectorEquiv.toContinuousLinearMap x :=
    vectorEquiv.hasFDerivAt.sub_const z
  have hd (i : Fin 2) :
      fderiv ℝ (a • v) x (axis i) i = a x + a x * (2 / κ) * (v x i)^2 := by
    rw [(ha.hasFDerivAt.smul hv).fderiv, add_apply, smul_apply,
      ContinuousLinearEquiv.coe_coe, e_axis, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    unfold a
    rw [fderiv_mul_const (he.const_mul M), fderiv_const_mul he, smul_apply,
      smul_apply, tubeExp_axis]
    simp [v,vectorEquiv_apply,unit]
    ring
  have hgrad : gradient (tubeCap κ η M z r) = a • v :=
    funext (tubeCap_gradient κ η M z r)
  rw [hgrad, divergence,Fin.sum_univ_two,hd,hd]
  unfold tubeLap
  change _ = M * tubeExp κ z r x * (4 / κ + 4 * ‖v x‖^2 / κ^2)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, a, div_eq_mul_inv]
  ring

end LocalizedBoundary
