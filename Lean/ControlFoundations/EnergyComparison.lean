module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyComparisonEstimate
public import ControlFoundations.RelativeSlice
public import ControlFoundations.SmoothReference

/-!
# Comparison of an arbitrary energy solution with a smooth reference

The weak solution may have an unprojected L² force. The exponential
factor involves only the time integral of the H¹ energy of the comparison
solution. In particular the bound is stable along smooth approximations.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set MeasureTheory FlowAnalysis Registry PhysicalForcedReference
open RealSmoothSobolev EnergyApproximation
open ForcedEnergyEstimate (rate rate_nonneg)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 900000

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2}

private theorem spatial_continuous (hu : Solution ν T x f u)
    {φ : C(Torus, Registry.Plane)} (hφ : IsSmooth φ) :
    ContinuousOn (fun s => testedRHS ν (u s) (f s) φ - pairing (f s) (toL2 φ)) (Icc 0 T) := by
  have hc : Continuous (fun w => - (ν * diffusion w φ) + transport w φ) :=
    (continuous_const.mul (WeakLimit.continuous_diffusion φ hφ)).neg.add
      (WeakLimit.continuous_transport φ hφ)
  apply (hc.comp_continuousOn hu.continuous).congr
  intro s _
  simp only [Function.comp_apply, testedRHS]
  ring

/-- The relative L² energy estimate for every solution of the weak
momentum and energy equations in the statement. -/
theorem relative_estimate (hν : 0 < ν) (hT : 0 < T)
    (hu : Solution ν T x f u)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (v : Reference (ν / period ^ 2) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t - velocity v t‖ ^ 2 ≤
      Real.exp ((2 + 2 * (ν / period ^ 2)) * T + rate (ν / period ^ 2) *
        (∫ s in Icc (0:ℝ) T, ‖realize 1 (v.state s)‖ ^ 2)) *
      (‖x - velocity v 0‖ ^ 2 + ∫ s in Icc (0:ℝ) T, ‖f s - drive v s‖ ^ 2) := by
  have hv : Solution ν T (velocity v 0) (drive v) (velocity v) := SmoothReference.solution hν hT v
  have hi : IntegrableOn (fun s => pairing (f s) (velocity v s)) (Icc 0 T) :=
    EnergyLimit.power_integrable hf (EnergyLimit.memLp_of_energy hv.energy_class)
  have hg : MemLp (drive v) 2 (volume.restrict (Icc 0 T)) := memLp_family T v.force
  have hF : IntegrableOn (fun s => ‖f s - drive v s‖ ^ 2) (Icc 0 T) :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  let A := fun s => 2 + 2 * (ν / period ^ 2) + rate (ν / period ^ 2) * ‖realize 1 (v.state s)‖ ^ 2
  let D := fun s => testedRHS ν (u s) (f s) (testV v s) + pairing (u s) (deriv (velocity v) s)
  have hA : ContinuousOn A (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul ((v.state_continuousOn 1).norm.pow 2))
  have hn (s : ℝ) : 0 ≤ A s := by
    have h := div_pos hν (sq_pos_of_pos period_pos)
    exact add_nonneg (by positivity) (mul_nonneg (rate_nonneg h) (sq_nonneg _))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => pairing (u r) (velocity v r) -
        ∫ z in (0:ℝ)..r, pairing (f z) (velocity v z)) (D s - pairing (f s) (velocity v s)) s := by
    have hs' := mem_Icc_of_Ioo hs
    have hc := spatial_continuous hu (testV_smooth v s)
    rw [toL2_testV] at hc
    exact moving_test hu hs (hf.integrable (by norm_num)).norm
      (velocity_hasDerivAt v s hs').differentiableAt hi
      (EnergyLimit.power_integrable hf (memLp_const _))
      (testV_smooth v s) (testV_div v s hs') (toL2_testV v s) hc
  have h := relative_gronwall hu hv hi hF hA hn hd (by
    intro s hs hreg
    unfold D
    rw [← sub_sub]
    exact relative_pointwise hν hT v hs (hu.solenoidal s (mem_Icc_of_Ioo hs)) hreg (f s)) ht
  have hR : IntervalIntegrable (fun s => ‖realize 1 (v.state s)‖ ^ 2) volume 0 T :=
    ((v.state_continuousOn 1).norm.pow 2).intervalIntegrable_of_Icc
      (μ := volume) hT.le
  unfold A at h
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hR.const_mul (rate (ν / period ^ 2))), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero, mul_comm T] at h
  simpa only [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc] using h

end ControlFoundations.EnergyComparison
