module
public import SingleControl.JumpEnergyChain
public import SingleControl.UniformPeriodicEstimate
public import ControlFoundations.ForceProjection

/-! # Periodic convection with the Euclidean operator norm -/
@[expose] public noncomputable section
namespace SingleControl.JumpEnergy.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalEnergy PhysicalStress PhysicalControlReachability PhysicalDifferenceEnergy
open PhysicalQuadratic ViscousProfiles CoreTransportSobolev
open PhysicalPhaseSpace (solenoidalFields)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open PhysicalObservations (realization physical)
open PhysicalForcedReference (Reference)
open EnergyApproximation (velocity)
open scoped InnerProductSpace Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T M t : ℝ} {u v : SmoothField}

open LocalizedBoundary.Spatial (vectorEquiv vectorEquiv_apply)

theorem euclidean (x y : ℝ × ℝ) :
    dot x y = ⟪vectorEquiv x,vectorEquiv y⟫_ℝ := by
  simp [dot,PiLp.inner_apply,Fin.sum_univ_two,vectorEquiv_apply,LocalizedBoundary.Spatial.vector,
    mul_comm]

theorem sharp_point (h : ∀ x ∈ unitCell, ‖Energy.gradientOperator v x‖ ≤ M)
    (w : SmoothField) (p) (hp : p ∈ unitCell) :
    |dot (transport w v p) (w.val p)| ≤ M * energyDensity w p := by
  have he : vectorEquiv (transport w v p) = Energy.gradientOperator v p (vectorEquiv (w.val p)) := by
    simp [PhysicalStress.transport,Energy.gradientOperator]
  have hw : energyDensity w p = ‖vectorEquiv (w.val p)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← euclidean]
    simp only [energyDensity,dot,sq]
  rw [euclidean,he,hw,sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((Energy.gradientOperator v p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h p hp) (norm_nonneg _))) (norm_nonneg _))

theorem sharp_mixed (hv : v ∈ solenoidalFields) (hw : u ∈ solenoidalFields)
    (h : ∀ x ∈ unitCell, ‖Energy.gradientOperator v x‖ ≤ M) :
    |(inner ℂ (mixed 0 v u).val (realize 0 u).val).re| ≤ M * ‖(realize 0 u).val‖^2 := by
  rw [mixed,RealSmoothSobolev.realize_apply,projectedMixed_inner_eq_background 0
    v u (smooth v) (smooth u) (periodic v) (periodic u) hv hw,physicalL2_inner_re]
  have hi : IntegrableOn (fun p => |dot (PhysicalStress.transport u v p) (u.val p)|) unitCell := ((dot_contDiff (transport_contDiff (smooth u) (smooth v))
    (smooth u)).continuous.abs.continuousOn).integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun p => M * energyDensity u p) unitCell :=
    ((continuous_const.mul (energyDensity_contDiff (smooth u)).continuous).continuousOn).integrableOn_compact
      isCompact_Icc
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hi hj measurableSet_Icc
    (sharp_point h u)).trans ?_)
  rw [integral_const_mul,← physicalL2_norm_sq u (smooth u) (periodic u)]
  exact le_rfl

end SingleControl.JumpEnergy.Periodic

