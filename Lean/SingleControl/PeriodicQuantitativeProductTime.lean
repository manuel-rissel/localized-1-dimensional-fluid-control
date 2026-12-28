module
public import SingleControl.PeriodicQuantitativeProductProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A priori bounds on the finite Fourier velocities and their derivatives -/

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
open FourierGalerkinForms (stokesVector)
variable {S : Finset Frequency} {t : ℝ}

def profile (j : ℕ) (S : Finset Frequency) : Space S →L[ℝ] FourierL2 :=
  (embedding j).comp (realizeMap S j)

theorem profile_norm (j : ℕ) (u : Space S) : ‖profile j S u‖ = ‖realize j (field S u)‖ := rfl

def advect (u : Space S) (j : ℕ) :=
  realize j (transportField (field S u) (field S u))

theorem advect_le (j : ℕ) (hj : 2 ≤ j+1) (u : Space S) :
    ‖advect u j‖ ≤ (4 * constant (j+1)) *
      ‖profile 2 S u‖ * ‖profile (j+1) S u‖ := by
  refine (transport (j+1) hj (field S u) (field S u)).trans (le_of_eq ?_)
  rw [profile_norm,profile_norm]
  ring

theorem flow (j : ℕ) (u : Space S) (f : ℝ → TorusL2) (t ν : ℝ) :
    physicalRhs S ν f t u =
      project S (f t) - ν • stokesVector S u - project S (advect u j).val := by
  change project S (f t - ν • (stokes 0 (field S u)).val -
    leray (advect u j).val) = _
  rw [map_sub,map_sub,map_smul,project_leray]
  rfl

theorem laplacian (j : ℕ) (u : Space S) :
    profile j S (stokesVector S u) = embedding j (stokes j (field S u)) := by
  change embedding j (realize j (field S (stokesVector S u))) = _
  rw [field_stokesVector]
  rfl

theorem laplacian_le (j : ℕ) (u : Space S) :
    ‖profile j S (stokesVector S u)‖ ≤ period^2 * ‖profile (j+2) S u‖ := by
  rw [laplacian,embed_norm,profile_norm]
  have h : period^2 = PhysicalPulseBounds.viscousConstant := by
    unfold PhysicalPulseBounds.viscousConstant period
    ring
  rw [h]
  exact PhysicalDriftLipschitz.stokes_norm_le _ _

theorem time_bound (j : ℕ) (hj : 2 ≤ j+1) (hν : 0 ≤ ν) (u : Space S)
    (f : ℝ → TorusL2) (g : Sobolev (j:ℝ)) (ht : f t = g.val) (hg : IsReal g.val) :
    ‖profile j S (physicalRhs S (ν/period^2) f t u)‖ ≤
      ν * ‖profile (j+2) S u‖ + ‖g‖ +
          (4 * constant (j+1)) * ‖profile 2 S u‖ * ‖profile (j+1) S u‖ := by
  rw [flow j,ht,map_sub,map_sub,map_smul]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [add_comm (ν * _),norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hν (sq_nonneg _))]
    refine add_le_add (contraction S j g hg) ?_
    refine (mul_le_mul_of_nonneg_left (laplacian_le j u)
      (div_nonneg hν (sq_nonneg _))).trans (le_of_eq ?_)
    rw [← mul_assoc,div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos period_pos))]
  · exact (contraction S j (advect u j) (RealSobolevReality.realize_isReal _ _)).trans
      (advect_le j hj u)

end SingleControl.PeriodicQuantitative
