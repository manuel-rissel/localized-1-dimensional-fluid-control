module
public import SingleControl.PeriodicQuantitativeProductTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The precise high-order Fourier differential inequality -/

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

def highRate (j : ℕ) (u v : Space S) := (inner ℂ (profile j S v) (profile j S u)).re

theorem rate_split (j : ℕ) (u : Space S) (g : Sobolev (j:ℝ)) (hg : IsReal g.val) :
    |highRate (j+1) u (project S g.val)| ≤ ‖g‖ * ‖profile (j+2) S u‖ :=
  split S j u g hg

theorem rate_ode (j : ℕ) (u : Space S) (f : ℝ → TorusL2) (t ν : ℝ) :
    highRate j u (physicalRhs S (ν/period^2) f t u) +
      ν * (‖profile (j+1) S u‖^2 - ‖profile j S u‖^2) =
    highRate j u (project S (f t)) - highRate j u (project S (advect u (j-1)).val) := by
  have hv : highRate j u (stokesVector S u) =
      period^2 * (‖profile (j+1) S u‖^2 - ‖profile j S u‖^2) := by
    rw [highRate,laplacian]
    exact viscous j (field S u)
  have he {r : ℝ} : highRate j u (r • stokesVector S u) =
      r * highRate j u (stokesVector S u) := by
    unfold highRate
    rw [map_smul]
    have hs (x : FourierL2) : r • x = (r:ℂ) • x := RCLike.real_smul_eq_coe_smul (K:=ℂ) r x
    rw [hs,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  have hsub (a b : Space S) : highRate j u (a-b) = highRate j u a - highRate j u b := by
    rw [highRate,map_sub,inner_sub_left,Complex.sub_re]
    rfl
  rw [flow (j-1),hsub,hsub,he,hv,← mul_assoc,div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos period_pos))]
  ring

theorem before_young (j : ℕ) (hj : 2 ≤ j+1) (u : Space S)
    (f : ℝ → TorusL2) (g : Sobolev (j:ℝ)) (ht : f t = g.val) (hg : IsReal g.val) :
    highRate (j+1) u (physicalRhs S (ν/period^2) f t u) +
      ν * (‖profile (j+2) S u‖^2 - ‖profile (j+1) S u‖^2) ≤
    (‖g‖ + (4 * constant (j+1)) * ‖profile 2 S u‖ * ‖profile (j+1) S u‖) *
      ‖profile (j+2) S u‖ := by
  rw [rate_ode,ht,sub_eq_add_neg,add_mul]
  refine add_le_add ((le_abs_self _).trans (rate_split j u g hg)) ((neg_le_abs _).trans ?_)
  exact (rate_split j u (advect u j) (RealSobolevReality.realize_isReal _ _)).trans
    (mul_le_mul_of_nonneg_right (advect_le j hj u) (norm_nonneg _))

end SingleControl.PeriodicQuantitative
