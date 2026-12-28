module
public import SingleControl.QuadrupoleRadial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Green formula, regularity and strict monotonicity of the angular coefficient -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

theorem integral_mean (t : ℝ) :
    t^3 * mean t = primitive 0 (fun s => s^2 * coefficient s) t := by
  have he := intervalIntegral.smul_integral_comp_mul_right
    (a := (0:ℝ)) (b := 1) (fun s => s^2 * coefficient s) t
  rw [smul_eq_mul,zero_mul,one_mul] at he
  rw [mean_integral,primitive,← he,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

theorem differential {t : ℝ} (ht : t ≠ 0) :
    t * deriv mean t + 3*mean t = coefficient t := by
  have hv := primitive_hasDerivAt
    (f := fun s : ℝ => s^2 * coefficient s)
    ((continuous_id.pow 2).mul smooth_coefficient.continuous) 0 t
  have hu := (((hasDerivAt_id' t).pow 3).mul
    (mean_smooth.differentiable (by simp) t).hasDerivAt)
  rw [← show (fun t => t^3 * mean t) = primitive 0 (fun s => s^2 * coefficient s)
    from funext integral_mean] at hv
  have h₁ := hu.unique hv
  norm_num at h₁
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  linear_combination h₁

theorem radial_equation (t : ℝ) :
    t * (4*t * deriv (deriv radial) t + 12 * deriv radial t + coefficient t) = 0 := by
  rw [radial_deriv]
  have hd := ((mean_smooth.differentiable (by simp) t).hasDerivAt.neg.div_const 4).deriv
  simp only [Pi.neg_apply] at hd
  rw [hd]
  by_cases he : t = 0
  · rw [he,zero_mul]
  rw [← differential he]
  ring

def g (r : ℝ) := radial (r^2)

theorem g_smooth : ContDiff ℝ ∞ g := radial_smooth.comp (contDiff_id.pow 2)

theorem g_zero : g 1 = 0 := by simpa [g] using radial_zero

theorem g_pos {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : 0 < g r :=
  radial_pos (by nlinarith [hr.1,hr.2] : r^2 < 1)

theorem g_deriv (r : ℝ) : deriv g r = -r/2 * mean (r^2) := by
  have he : HasDerivAt g _ r := (radial_smooth.differentiable (by simp)
    (r^2)).hasDerivAt.comp r ((hasDerivAt_id' r).pow 2)
  rw [he.deriv,radial_deriv]
  norm_num
  ring

theorem g_deriv_neg {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) : deriv g r < 0 := by
  rw [g_deriv]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hr.1) (by norm_num))
    (mean_pos (by nlinarith [hr.1,hr.2]))

theorem g_strict : StrictAntiOn g (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) g_smooth.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ hx => g_deriv_neg (Ioo_subset_Ioc_self hx)

end SingleControl.Quadrupole
