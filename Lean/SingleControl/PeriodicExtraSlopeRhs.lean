module
public import SingleControl.PeriodicQuantitativeProductSmooth
public import SingleControl.PeriodicQuantitative

/-! # The time derivative of smooth forced reference trajectories -/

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

private theorem viscosity_bound (j : ℕ) (hν : 0 ≤ ν) (u : SmoothField) :
    ‖(ν/period^2) • stokes j u‖ ≤ ν * ‖realize (j+2) u‖ := by
  have hd : period^2 = PhysicalPulseBounds.viscousConstant := by
    unfold PhysicalPulseBounds.viscousConstant period
    ring
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hν (sq_nonneg _))]
  have h := PhysicalDriftLipschitz.stokes_norm_le j u
  rw [← hd] at h
  exact (mul_le_mul_of_nonneg_left h (div_nonneg hν (sq_nonneg _))).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ period_pos.ne')])

theorem rhs_estimate (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (u f : SmoothField) :
    ‖rhs j (ν/period^2) u f‖ ≤ ν * ‖realize (j+2) u‖ + ‖realize j f‖ +
      (4 * constant (j+1)) * ‖realize 2 u‖ * ‖realize (j+1) u‖ := by
  change ‖projection (j:ℝ) (realize j f) - (ν/period^2) • stokes j u -
    projection (j:ℝ) (realize j (transportField u u))‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [add_comm (ν * _)]
    exact (norm_sub_le _ _).trans
      (add_le_add (projection_norm_le _ _) (viscosity_bound j hν u))
  · refine (projection_norm_le _ _).trans
      ((PeriodicQuantitative.transport (j+1) hj u u).trans (le_of_eq ?_))
    ring

def slopeCost (j : ℕ) (ν M : ℝ) := convectionBound (j+1) * (M+M) + ν

theorem slopeCost_nonneg (j : ℕ) (hν : 0 ≤ ν) (hM : 0 ≤ M) : 0 ≤ slopeCost j ν M :=
  add_nonneg (mul_nonneg (convectionBound_nonneg _) (add_nonneg hM hM)) hν

/-- The coefficient of the highest difference depends only on a bound
one order below, so it is uniform along strong approximations. -/
theorem rhs_distance (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (u v f g : SmoothField)
    (hu : ‖realize (j+1) u‖ ≤ M) (hv : ‖realize (j+1) v‖ ≤ M) :
    dist (rhs j (ν/period^2) u f) (rhs j (ν/period^2) v g) ≤
      dist (realize j f) (realize j g) + slopeCost j ν M *
        dist (realize (j+2) u) (realize (j+2) v) := by
  have hl : ‖realize (j+1) (u-v)‖ ≤ ‖realize (j+2) (u-v)‖ := by
    have h := lowerNat_norm_le (j+1) (j+2) (by omega) (realize (j+2) (u-v))
    rwa [lowerNat_realize _ _ _ (u-v)] at h
  have hi := (interaction_bound (j+1) hj u v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hu hv) (convectionBound_nonneg _))
      hl (norm_nonneg _) (mul_nonneg (convectionBound_nonneg _) (add_nonneg
        ((norm_nonneg _).trans hu) ((norm_nonneg _).trans hv))))
  rw [dist_eq_norm,ForcedHighCauchy.residual_equation,dist_eq_norm,dist_eq_norm,
    ← map_sub,← map_sub,slopeCost,add_mul,← add_assoc]
  refine (norm_sub_le _ _).trans (add_le_add ((projection_norm_le _ _).trans ?_)
    (viscosity_bound j hν _))
  rw [ForcedHighCauchy.residual,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hi)

end SingleControl.PeriodicExtra
