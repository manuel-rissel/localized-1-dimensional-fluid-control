module
public import SingleControl.TorqueProfile
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # The angular moment in polar coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample Dependency TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {a : ℝ} {z o : Plane} {w : X Ω}

open Real

theorem polar (g : ℝ → ℝ) :
    (∫ x, 2 * g (Profile.sq x) * Profile.sq x) =
      4 * π * ∫ r in Ioi (0:ℝ), r^3 * g (r^2) := by
  rw [← integral_comp_polarCoord_symm]
  have hs (x : ℝ × ℝ) : Profile.sq (polarCoord.symm x) = x.1^2 := by
    change (x.1 * cos x.2)^2 + (x.1 * sin x.2)^2 = x.1^2
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have he (x : ℝ × ℝ) : x.1 • (2 * g (Profile.sq (polarCoord.symm x)) *
      Profile.sq (polarCoord.symm x)) = (x.1^3 * g (x.1^2)) * 2 := by
    rw [hs,smul_eq_mul]
    ring
  simp_rw [he]
  rw [polarCoord_target,Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => r^3 * g (r^2)) (fun _ : ℝ => (2:ℝ)),
    setIntegral_const,volume_real_Ioo_of_le (neg_le_self pi_pos.le),smul_eq_mul]
  ring

theorem radial {O : Set Plane} {g : ℝ → ℝ} (h : Supported O (Profile.atCentre g z)) (o : Plane) :
    momentum o (Profile.atCentre g z) = -4 * π * ∫ r in Ioi (0:ℝ), r^3 * g (r^2) := by
  rw [radial_momentum h,polar]
  ring

end SingleControl.Torque

