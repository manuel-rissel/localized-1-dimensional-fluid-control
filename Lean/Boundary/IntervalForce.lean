module

public import Boundary.EnergyVelocity
public import Boundary.Gluing
public import Boundary.Energy

/-!
# The given force on the last interval

Changing the origin of time in the free evolution preserves the L²
integral of the physical force over the selected interval.
-/

@[expose] public section

namespace LocalizedBoundary.Free
open Spatial Set MeasureTheory
variable {Ω : Set Plane} {F : ℝ → H Ω} {T d : ℝ}

theorem shift_force (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hd : 0 ≤ d) (hdT : d ≤ T) :
    MemLp (fun t => F (T-d+t)) 2 (volume.restrict (Icc 0 d)) := by
  simpa only [fastTime,one_mul] using fastTime_memLp (δ := 1) (b := T)
    zero_lt_one hd (by simpa only [one_mul] using sub_nonneg.mpr hdT) le_rfl hf

theorem shift_work (_hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (_hd : 0 ≤ d) (_hdT : d ≤ T) :
    (∫ r in (0:ℝ)..d, ‖F (T-d+r)‖^2) = (∫ r in T-d..T, ‖F r‖^2) := by
  simpa only [fastTime,one_mul] using fastTime_integral T d 1 (fun r => ‖F r‖^2)

theorem shift_work_le (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hd : 0 ≤ d) (hdT : d ≤ T) :
    (∫ r in (0:ℝ)..d, ‖F (T-d+r)‖^2) ≤ (∫ r in (0:ℝ)..T, ‖F r‖^2) := by
  rw [shift_work hf hd hdT,intervalIntegral.integral_of_le (sub_le_self T hd),
    intervalIntegral.integral_of_le (hd.trans hdT)]
  apply integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc
    (sub_nonneg.mpr hdT) le_rfl)) (ae_of_all _ fun r => sq_nonneg _)
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mono_measure
    (Measure.restrict_mono_set _ Ioc_subset_Icc_self)

end LocalizedBoundary.Free
