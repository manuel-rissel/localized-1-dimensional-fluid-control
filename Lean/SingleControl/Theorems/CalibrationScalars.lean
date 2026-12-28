module
public import SingleControl.ClockCancellation
public import SingleControl.Theorems.CalibrationPacket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The surviving bump coefficient and the signed passive displacement -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {a b α A₀ θ L K : ℝ} {b₀ : ℝ → ℝ}

/-- The actual scalar coefficient of the bump in the compensated program. -/
def refundCoefficient (a b α A₀ θ : ℝ) (b₀ : ℝ → ℝ) :=
  Clock.netCost a b ((α+1)*θ*A₀) (θ^6*A₀) b₀

/-- The first moment of the passive pulse, with the sign used by the
window multiplier. -/
def passiveCoefficient (A₀ θ : ℝ) (b₀ : ℝ → ℝ) :=
  -(θ^6*A₀)*Pulse.mass b₀

theorem refundCoefficient_eq (a b α A₀ θ : ℝ) (hb : Preparation b₀) :
    refundCoefficient a b α A₀ θ b₀ =
      (b-a)*A₀*((1+α)*θ + θ^6*(∫ t in (0:ℝ)..1, b₀ t)) := by
  rw [refundCoefficient,Clock.netCost,Clock.prep_mass hb]
  ring

theorem passiveCoefficient_eq (A₀ θ : ℝ) (hb : Preparation b₀) :
    passiveCoefficient A₀ θ b₀ = -A₀*θ^6*(∫ t in (0:ℝ)..1, b₀ t) := by
  rw [passiveCoefficient,Clock.prep_mass hb]
  ring

theorem passiveCoefficient_bound (b₀ : ℝ → ℝ) (hA : 0 ≤ A₀) (hθ : θ ∈ Icc (0:ℝ) 1) :
    |passiveCoefficient A₀ θ b₀| ≤ |Pulse.mass b₀| * (A₀*θ) := by
  have hθ₀ := hθ.1
  have hθ₆ := pow_le_of_le_one hθ.1 hθ.2 (show (6:ℕ) ≠ 0 by decide)
  rw [passiveCoefficient,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ θ^6 * A₀)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ₆ hA)
    (abs_nonneg _)).trans_eq (by ring)

theorem refundCoefficient_bound (a b α : ℝ) (b₀ : ℝ → ℝ)
    (hA : 0 ≤ A₀) (hθ : θ ∈ Icc (0:ℝ) 1) :
    |refundCoefficient a b α A₀ θ b₀| ≤
      (|b-a| * (|α+1|+|Pulse.mass b₀|)) * (A₀*θ) := by
  have h := passiveCoefficient_bound b₀ hA hθ
  rw [passiveCoefficient,abs_mul,abs_neg,← abs_mul] at h
  rw [refundCoefficient,Clock.netCost,abs_mul,mul_assoc |b-a|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [add_mul |α+1| |Pulse.mass b₀|]
  refine add_le_add ?_ h
  rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hθ.1,mul_assoc,mul_comm θ]

theorem correction_first_order {e : Wall L} (hA : 0 < A₀)
    (he : ‖e‖ ≤ K*θ*√L) : ‖e‖ ≤ (K*√L/A₀)*(A₀*θ) := by
  exact he.trans_eq (by rw [← mul_assoc,div_mul_cancel₀ _ hA.ne']; ring)

end SingleControl.Calibration
