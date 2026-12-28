module
public import Boundary.ForcedDifference
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # An exponential envelope for lagged drifts -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set MeasureTheory Filter Topology Real
set_option maxHeartbeats 500000

variable {q : ℝ → ℝ} {A C T : ℝ}

/-- The exponential envelope closes an induction even for a large
drift. The integral term uses the current iterate. -/
theorem envelope (hq : ContinuousOn q (Icc 0 T)) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, q t ≤ A/2 * exp (2*C*t) + C * ∫ r in (0:ℝ)..t, q r)
    (t : ℝ) (ht : t ∈ Icc 0 T) : q t ≤ A * exp (2*C*t) := by
  let g := fun r => q r - A * exp (2*C*r)
  have hg : ContinuousOn g (Icc 0 T) :=
    hq.sub (by fun_prop)
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) :
      g s ≤ 0 + ∫ r in (0:ℝ)..s, C * g r := by
    have hq' : IntervalIntegrable q volume 0 s :=
      ContinuousOn.intervalIntegrable_of_Icc hs.1
        (hq.mono (Icc_subset_Icc_right hs.2))
    have he : IntervalIntegrable (fun r => A * exp (2*C*r)) volume 0 s :=
      (by fun_prop : Continuous (fun r => A * exp (2*C*r))).intervalIntegrable _ _
    have hn : 2*C * (∫ r in (0:ℝ)..s, exp (2*C*r)) = exp (2*C*s) - 1 := by
      rw [intervalIntegral.mul_integral_comp_mul_left (f := exp) (2*C),integral_exp,mul_zero,exp_zero]
    unfold g
    rw [zero_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hq' he,
      intervalIntegral.integral_const_mul]
    linear_combination hb s hs + A/2 * hn + 1/2 * ha
  have h := LocalizedBoundary.gronwall_majorant (a := fun _ => C) hg (integrable_const _)
    (Eventually.of_forall fun _ => hc) hi t ht
  rw [mul_zero] at h
  exact sub_nonpos.mp h

end SingleControl.Cone.Rough
