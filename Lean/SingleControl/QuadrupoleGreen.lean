module
public import SingleControl.QuadrupoleODE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The weighted radial equation and its normalization -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

theorem weighted (r : ℝ) :
    r^5 * deriv g r = -(1/2) * primitive 0 (fun u => u^2 * coefficient u) (r^2) := by
  rw [g_deriv,← integral_mean]
  ring

theorem weighted_deriv (r : ℝ) :
    HasDerivAt (fun s => s^5 * deriv g s) (-(r^3 * h r)) r := by
  have hv := primitive_hasDerivAt (f := fun s : ℝ => s^2 * coefficient s)
    ((continuous_id.pow 2).mul smooth_coefficient.continuous) 0 (r^2)
  have hu := (hv.comp (h := fun s : ℝ => s^2) r ((hasDerivAt_id' r).pow 2)).const_mul (-(1/2):ℝ)
  rw [show (fun s => s^5 * deriv g s) = fun s =>
    -(1/2) * primitive 0 (fun u => u^2 * coefficient u) (s^2) from funext weighted]
  convert hu using 1
  · rfl
  unfold h
  norm_num
  ring

theorem weighted_integral (r : ℝ) :
    r^5 * deriv g r = -(∫ s in (0:ℝ)..r, s^3 * h s) := by
  have hc : Continuous (fun s : ℝ => -(s^3 * h s)) :=
    ((continuous_id.pow 3).mul
      ((continuous_id.pow 2).mul (smooth_coefficient.continuous.comp (continuous_id.pow 2)))).neg
  rw [← intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => weighted_deriv x) (hc.intervalIntegrable _ _)]
  simp

theorem radial_law (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
    deriv (fun s => s^5 * deriv g s) r = -(r^3 * h r) ∧
    r^5 * deriv g r = -(∫ s in (0:ℝ)..r, s^3 * h s) ∧ r^5 * deriv g r < 0 :=
  ⟨(weighted_deriv r).deriv,weighted_integral r,
    mul_neg_of_pos_of_neg (pow_pos hr.1 _) (g_deriv_neg hr)⟩

end SingleControl.Quadrupole
