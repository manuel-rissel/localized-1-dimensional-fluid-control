module
public import SingleControl.JumpEnergyMixed
public import SingleControl.UniformPeriodicGenerated

/-! # The periodic kinetic inequality before applying Young's inequality -/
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

open TorusFourier TorusSobolev PhysicalEnergyEvolution PhysicalLadyzhenskaya
open SobolevLens PhysicalSobolevLowering RealOrderPhysicalTrajectories TorusSmooth SmoothSobolev
open UniformPeriodic (U0 physical_pullback norm_realization zero_norm)

theorem normalized_force (f g : SmoothField) :
    ‖(projection ((0 : ℕ) : ℝ) (realize 0 (f-g))).val‖ =
      ‖ForceProjection.project (physical f-physical g)‖ / period := by
  apply (eq_div_iff period_pos.ne').mpr
  refine Eq.trans ?_ ((PeriodL2.pullback period_pos).norm_map
    (ForceProjection.project (physical f - physical g)))
  rw [ForceProjection.pullback_project,
    ← PhysicalObservations.realization_realize 0,← PhysicalObservations.realization_realize 0,
    ← map_sub,← map_sub,physical_pullback,projection_underlying,leray.map_smul_of_tower,norm_smul,
    Real.norm_of_nonneg period_pos.le,mul_comm]

theorem kinetic (hν : 0 ≤ ν) (f g : SmoothField)
    (hu : ∀ p, PhysicalStress.divergence (u : PhysicalStress.Plane → PhysicalStress.Plane) p = 0)
    (hv : ∀ p, PhysicalStress.divergence (v : PhysicalStress.Plane → PhysicalStress.Plane) p = 0)
    (h : ∀ x ∈ unitCell, ‖Energy.gradientOperator v x‖ ≤ M) :
    2 * (inner ℂ (rhs 0 ν u f - rhs 0 ν v g).val (realize 0 (u-v)).val).re ≤
      2 * (M * ‖(realize 0 (u-v)).val‖^2 +
        ‖ForceProjection.project (physical f-physical g)‖ / period * ‖(realize 0 (u-v)).val‖) := by
  have hd : ∀ p, PhysicalStress.divergence (u - v : SmoothField) p = 0 := by
    intro p
    rw [ShiftedRemainderFromFree.divergence_sub, hu, hv, sub_zero]
  have heq := congrArg (fun q : Sobolev ((0 : ℕ) : ℝ) => q.val)
    (SmoothForcedStability.difference_equation 0 ν u v f g)
  have hh := congrArg (fun z : TorusL2 => (inner ℂ z (realize 0 (u - v)).val).re) heq
  change (inner ℂ ((rhs 0 ν u f - rhs 0 ν v g).val + (mixed 0 v (u - v)).val +
    ν • (viscosity 0 (u - v)).val + (PhysicalDifferenceEnergy.convection 0 (u - v)).val)
      (realize 0 (u - v)).val).re = (inner ℂ
        (projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val (realize 0 (u - v)).val).re at hh
  have ha : (inner ℂ (viscosity 0 (u - v)).val (realize 0 (u - v)).val).re =
      gradientEnergy (u - v) :=
    viscousSobolev_dissipation 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))
  have hb : (inner ℂ (PhysicalDifferenceEnergy.convection 0 (u - v)).val (realize 0 (u - v)).val).re = 0 := by
    change (inner ℂ (selfConvection 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))).val
      (planarSobolev 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))).val).re = 0
    rw [selfConvection_inner_zero 0 (u - v : SmoothField)
      (smooth (u - v)) (periodic (u - v)) hd, Complex.zero_re]
  simp only [inner_add_left, Complex.add_re, inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul,
    ha, hb, add_zero] at hh
  have hm := neg_le_abs _ |>.trans (sharp_mixed (v := v) (u := u-v) hv hd h)
  have hr := (le_abs_self _).trans (PhysicalEnergyEvolution.abs_real_inner_le_norm
    (projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val (realize 0 (u - v)).val)
  rw [normalized_force] at hr
  have hn : 0 ≤ gradientEnergy (u-v) := by unfold gradientEnergy; positivity
  linarith only [hh,hm,hr,mul_nonneg hν hn]

end SingleControl.JumpEnergy.Periodic

