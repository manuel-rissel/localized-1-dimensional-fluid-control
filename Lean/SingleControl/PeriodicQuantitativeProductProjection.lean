module
public import SingleControl.PeriodicQuantitativeProductEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Fourier testing of the true finite-dimensional projection -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open TorusSobolev TorusFourier FourierLeray FourierSobolevEnergy
open TorusSmooth SmoothSobolev SobolevLens PhysicalStress CoreTransportSobolev
open SobolevScale SobolevProduct SobolevProductSplits SobolevProductEstimates
open PhysicalHighEnergy SharpNonlinearEnergy
open BoundedDerivative SobolevDerivativeBounds
open ControlFoundations.ForcedHighCauchy

open TorusLaplacian PhysicalEnergy PhysicalEnergyEvolution ViscousProfiles
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes)
open PhysicalTranslatedControl (transportField)
open FourierGalerkinSpace FourierGalerkinEvolution FourierGalerkinDerivatives
open FourierGalerkinProjection RealSobolevDensity TorusReal
open ControlFoundations.Registry (period period_pos)
open FourierGalerkinSpace (field Space)

theorem test (S : Finset Frequency) (j : ℕ) (u : Space S)
    (g : Sobolev (j:ℝ)) (hg : IsReal g.val) :
    inner ℂ (embedding j (realize j (field S (project S g.val))))
      (embedding j (realize j (field S u))) =
      inner ℂ (embedding j g) (embedding j (realize j (field S u))) := by
  classical
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  simp only [embed_apply,field_underlying]
  by_cases hk : k ∈ symmetricSet S
  · have hu := leray_coefficient u.val k
    rw [leray_fixed] at hu
    rw [project_fourier_real S _ hg k,ite_eq_left hk,inner_smul_left,inner_smul_right,
      multiplier_self_adjoint,← hu,inner_smul_left,inner_smul_right]
  · rw [coefficient_zero S u k hk,smul_zero,inner_zero_right,inner_zero_right]

theorem contraction (S : Finset Frequency) (j : ℕ)
    (g : Sobolev (j:ℝ)) (hg : IsReal g.val) :
    ‖realize j (field S (project S g.val))‖ ≤ ‖g‖ := by
  let v := realize j (field S (project S g.val))
  have hh := congrArg Complex.re (test S j (project S g.val) g hg)
  rw [complex_inner_self_re,embed_norm] at hh
  have h : ‖v‖^2 ≤ ‖g‖ * ‖v‖ := by
    rw [show ‖v‖^2 = _ from hh]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  by_cases hv : ‖v‖ = 0
  · exact hv.le.trans (norm_nonneg _)
  · rw [sq] at h
    exact le_of_mul_le_mul_right h ((norm_nonneg v).lt_of_ne (Ne.symm hv))

theorem split (S : Finset Frequency) (j : ℕ) (u : Space S)
    (g : Sobolev (j:ℝ)) (hg : IsReal g.val) :
    |(inner ℂ (embedding (j+1) (realize (j+1) (field S (project S g.val))))
      (embedding (j+1) (realize (j+1) (field S u)))).re| ≤
      ‖g‖ * ‖realize (j+2) (field S u)‖ := by
  rw [shift j _ _ (realize j (field S (project S g.val))) (realize (j+2) (field S u))
    (by rw [field_underlying,field_underlying]) (by rw [field_underlying,field_underlying])]
  refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
  rw [embed_norm,embed_norm]
  exact mul_le_mul_of_nonneg_right (contraction S j g hg) (norm_nonneg _)

end SingleControl.PeriodicQuantitative
