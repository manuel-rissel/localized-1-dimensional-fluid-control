module
public import SingleControl.JumpEnergyDifferential

/-! # Physical energy comparison against a smooth periodic path -/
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

open UniformPeriodic (U0 zero_norm discrepancy_derivative)
open PhysicalForcedReference (field)
open PhysicalObservations (realization_realize)
open EnergyApproximation (drive)
open ForceProjection (project)
variable {Y G : ℝ → SmoothField} {m : ℝ → ℝ}

/-- The balancing force may be any smooth field at each time. Only
its physical L² value is required to vary continuously. -/
structure Comparator (ν T : ℝ) (Y G : ℝ → SmoothField) (m : ℝ → ℝ) : Prop where
  div : ∀ t ∈ Icc 0 T, Y t ∈ solenoidalFields
  dt : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => realize 0 (Y s)) (rhs 0 ν (Y t) (G t)) t
  force : ContinuousOn (fun t => physical (G t)) (Icc 0 T)
  size : ContinuousOn m (Icc 0 T)
  nonnegative : ∀ t, 0 ≤ m t
  gradient : ∀ t ∈ Icc 0 T, ∀ x ∈ unitCell, ‖Energy.gradientOperator (Y t) x‖ ≤ m t

theorem smooth_norm (hν : 0 ≤ ν) (a : Reference (ν / period^2) T) (b : Comparator (ν / period^2) T Y G m)
    (ht : t ∈ Icc 0 T) :
    ‖velocity a t - physical (Y t)‖ ≤ Real.exp (∫ s in (0:ℝ)..T, m s) *
      (‖velocity a 0 - physical (Y 0)‖ +
        ∫ s in (0:ℝ)..T, ‖project (drive a s - physical (G s))‖) := by
  let q := fun s => ‖(realize 0 (a.state s - Y s)).val‖
  let r := fun s => ‖project (drive a s - physical (G s))‖
  have hc : ContinuousOn q (Icc 0 T) := by
    have hb : ContinuousOn (fun s => realize 0 (Y s)) (Icc 0 T) :=
      fun s hs => (b.dt s hs).continuousAt.continuousWithinAt
    simp only [q,← zero_norm,map_sub]
    exact ((a.state_continuousOn 0).sub hb).norm
  have hf : Continuous (fun s => drive a s) := by
    simp only [drive,← realization_realize 0]
    exact (realization 0).continuous.comp (PhysicalForcedReference.field_contDiff a.force 0).continuous
  have hr : ContinuousOn r (Icc 0 T) :=
    (project.continuous.comp_continuousOn (hf.continuousOn.sub b.force)).norm
  have h : q t ≤ Real.exp (∫ s in (0:ℝ)..T, m s) *
      (q 0 + ∫ s in (0:ℝ)..T, r s / period) := by
    apply differentiable_bound ht b.size (hr.div_const period) b.nonnegative
      (fun _ => div_nonneg (norm_nonneg _) period_pos.le) hc (fun _ => norm_nonneg _)
    intro s hs
    have hs' := mem_Icc_of_Ioo hs
    exact ⟨_,discrepancy_derivative (a.hasDerivAt 0 s hs') (b.dt s hs'),
      kinetic (div_nonneg hν (sq_nonneg _)) (field a.force s) (G s) (a.divergence s hs') (b.div s hs') (b.gradient s hs')⟩
  have he (s : ℝ) : ‖velocity a s - physical (Y s)‖ = period * q s := by
    rw [velocity,EnergyApproximation.norm_physical]
    simp only [q,map_sub]
    rfl
  rw [he,he]
  rw [intervalIntegral.integral_div] at h
  convert mul_le_mul_of_nonneg_left h period_pos.le using 1
  unfold r
  have hp := period_pos
  field_simp

end SingleControl.JumpEnergy.Periodic

