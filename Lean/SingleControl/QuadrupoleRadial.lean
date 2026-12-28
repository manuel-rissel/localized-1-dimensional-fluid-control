module
public import Planar.InteriorProof.PropSeed
public import Planar.SmoothReturn.CompactIntegral
public import SingleControl.UnitRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Smooth radial primitive for the quadrupole -/

@[expose] public noncomputable section
namespace SingleControl.Quadrupole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Moments FlowAnalysis.Cutoff FlowAnalysis.TestPrimitive
open scoped Topology InnerProductSpace ContDiff

def coefficient : ℝ → ℝ := seedCoefficient 0.48

def h (r : ℝ) := r^2 * coefficient (r^2)

theorem h_formula (r : ℝ) : h r = r^2 * theta (1-r^2/0.48^2) := by
  rw [h,coefficient,seedCoefficient_formula (by norm_num : (0:ℝ) < 0.48)]

theorem smooth_coefficient : ContDiff ℝ ∞ coefficient := seedCoefficient_contDiff _

/-- No division by a power of the radius occurs at the origin. -/
def mean (t : ℝ) := ∫ s in Icc (0:ℝ) 1, s^2 * coefficient (s*t)

theorem mean_smooth : ContDiff ℝ ∞ mean := by
  apply Planar.Interior.SmoothReturn.smooth_integral (K := Icc (0:ℝ) 1)
    (f := fun p : ℝ × ℝ => p.2^2 * coefficient (p.2*p.1)) isCompact_Icc
  exact (contDiff_snd.pow 2).mul (smooth_coefficient.comp (contDiff_snd.mul contDiff_fst))

theorem mean_integral (t : ℝ) :
    mean t = ∫ s in (0:ℝ)..1, s^2 * coefficient (s*t) := by
  rw [mean,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

theorem mean_pos {t : ℝ} (ht : t ≤ 1) : 0 < mean t := by
  rw [mean_integral]
  refine intervalIntegral.integral_pos zero_lt_one
    (((continuous_id.pow 2).mul (smooth_coefficient.continuous.comp
      (continuous_id.mul continuous_const))).continuousOn) ?_ ?_
  · exact fun s _ => mul_nonneg (sq_nonneg _) (seedCoefficient_nonneg _ _)
  · exact ⟨1/8,by constructor <;> norm_num,
      mul_pos (by norm_num) (seedCoefficient_pos (by linarith))⟩

def radial : ℝ → ℝ := primitive 1 (fun t => -mean t/4)

theorem radial_smooth : ContDiff ℝ ∞ radial :=
  primitive_contDiff (mean_smooth.neg.div_const _) _

theorem radial_deriv : deriv radial = fun t => -mean t/4 :=
  primitive_deriv (mean_smooth.continuous.neg.div_const _) _

theorem radial_zero : radial 1 = 0 := by simp [radial,primitive]

theorem radial_pos {t : ℝ} (ht : t < 1) : 0 < radial t := by
  rw [radial,primitive,intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos ht
    ((mean_smooth.continuous.neg.div_const _).neg.continuousOn) ?_ ?_
  · intro s hs
    simpa only [neg_div,neg_neg] using (div_pos (mean_pos hs.2) (by norm_num : (0:ℝ)<4)).le
  · refine ⟨1,right_mem_Icc.mpr ht.le,?_⟩
    simpa only [neg_div,neg_neg] using div_pos (mean_pos le_rfl) (by norm_num : (0:ℝ)<4)

end SingleControl.Quadrupole
