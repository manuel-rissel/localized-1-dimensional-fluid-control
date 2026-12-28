module
public import SingleControl.PeriodicExtraSlopeRhs

/-! # Slopes and their estimates in physical coordinates -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev TorusSobolev
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes convection)
open PhysicalTranslatedControl (transportField)
open PhysicalSobolevLowering (lowerNat_norm_le lowerNat_realize)
open ControlFoundations.ForcedHighCauchy (interaction_bound convectionBound convectionBound_nonneg)
open ControlFoundations.SobolevObservations (H forget)
open ControlFoundations.PhysicalObservations (physical realization realization_realize)
open ControlFoundations.EnergyApproximation (velocity drive)
open SingleControl.PeriodicQuantitative
open SingleControl.TorusEvolution (Path)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j k : ℕ} {ν T b M : ℝ}

open PeriodRealSobolev (rescale norm_rescale)
open PhysicalForcedReference (field_contDiff)
local notation "driveField" => PhysicalForcedReference.field
local notation "liftField" => SobolevObservations.field

def slopeField (j : ℕ) (w : Model ν T) (t : ℝ) : H j :=
  rescale period_pos (j:ℝ)
    (rhs j (ν/period^2) (w.state t) (driveField w.force t))

theorem slope_derivative (j : ℕ) (w : Model ν T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => liftField j (w.state s)) (slopeField j w t) t :=
  (rescale period_pos (j:ℝ)).hasFDerivAt.comp_hasDerivAt t (w.hasDerivAt j t ht)

theorem slope_dist (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (w v : Model ν T) (s t : ℝ)
    (hw : ‖realize (j+1) (w.state s)‖ ≤ M) (hv : ‖realize (j+1) (v.state t)‖ ≤ M) :
    dist (slopeField j w s) (slopeField j v t) ≤
      dist (liftField j (driveField w.force s)) (liftField j (driveField v.force t)) +
      slopeCost j ν M * dist (liftField (j+2) (w.state s)) (liftField (j+2) (v.state t)) := by
  have he (i : ℕ) (x y : Sobolev (i:ℝ)) :
      dist (rescale period_pos (i:ℝ) x) (rescale period_pos (i:ℝ) y) = period * dist x y := by
    rw [dist_eq_norm,← map_sub,norm_rescale,dist_eq_norm]
  have hf (i : ℕ) (x y : SmoothField) :
      dist (liftField i x) (liftField i y) = period * dist (realize i x) (realize i y) :=
    he i _ _
  rw [slopeField,slopeField,he,hf,hf,mul_left_comm (slopeCost _ _ _),← mul_add]
  exact mul_le_mul_of_nonneg_left (rhs_distance hj hν _ _ _ _ hw hv) period_pos.le

theorem slope_continuous (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (w : Model ν T) :
    ContinuousOn (slopeField j w) (Icc 0 T) := by
  obtain ⟨M,_,hM⟩ := w.exists_state_bound (j+1)
  have hu : ContinuousOn (fun t => liftField (j+2) (w.state t)) (Icc 0 T) :=
    (rescale period_pos ((j+2:ℕ):ℝ)).continuous.comp_continuousOn (w.state_continuousOn _)
  have hf : Continuous (fun t => liftField j (driveField w.force t)) :=
    (rescale period_pos (j:ℝ)).continuous.comp (field_contDiff w.force j).continuous
  intro t ht
  have h := (tendsto_iff_dist_tendsto_zero.mp (hf.continuousWithinAt (s := Icc 0 T)
    (x := t))).add ((tendsto_iff_dist_tendsto_zero.mp (hu t ht)).const_mul (slopeCost j ν M))
  rw [mul_zero,add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (eventually_mem_nhdsWithin.mono fun s hs => slope_dist hj hν w w s t (hM s hs) (hM t ht)) h

theorem slope_estimate (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (w : Model ν T) (t : ℝ) :
    hsNorm j (forget j (slopeField j w t)) ≤
      ν * hsNorm (j+2) (velocity w t) + hsNorm j (drive w t) +
      (4 * constant (j+1)) * hsNorm 2 (velocity w t) * hsNorm (j+1) (velocity w t) := by
  let u := w.state t
  let f := driveField w.force t
  change hsNorm j (realization j (rhs j (ν/period^2) u f)) ≤ _
  rw [load_norm]
  simp only [velocity,drive,SobolevLimit.hsNorm_physical]
  refine (mul_le_mul_of_nonneg_left (rhs_estimate hj hν u f) (sq_nonneg period)).trans ?_
  have hp := le_mul_of_one_le_left
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (constant_nonneg (j+1))) (norm_nonneg (realize 2 u))) (norm_nonneg (realize (j+1) u)))
    period_ge
  dsimp only [u,f] at *
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg period)]

end SingleControl.PeriodicExtra
