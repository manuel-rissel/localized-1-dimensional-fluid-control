module
public import SingleControl.PeriodicQuantitativeProductGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Transfer of the Galerkin differential estimates to period 2π -/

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
open ControlFoundations.Registry (L2 hsNorm)
open ControlFoundations.PhysicalObservations (physical realization realization_realize)

def torus (S : Finset Frequency) : Space S →L[ℝ] L2 := (realization 0).comp (realizeMap S 0)

theorem torus_norm (j : ℕ) (u : Space S) : hsNorm j (torus S u) = period^2 * ‖profile j S u‖ := by
  change hsNorm j (realization 0 (realize 0 (field S u))) = _
  rw [realization_realize,ControlFoundations.SobolevLimit.hsNorm_physical,profile_norm]

theorem load_norm (j : ℕ) (g : Sobolev (j:ℝ)) :
    hsNorm j (realization j g) = period^2 * ‖g‖ := by
  change hsNorm j (PeriodRealSobolev.rescale period_pos (j:ℝ) g).val = _
  rw [ControlFoundations.ForceBochner.norm_eq,PeriodRealSobolev.norm_rescale,pow_two,mul_assoc]

theorem period_ge : 1 ≤ period^2 := by
  apply one_le_pow₀
  unfold period
  linarith [Real.pi_gt_three]

private theorem scale_time {r y z x f c a : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : r ≤ ν*y + f + c*z*x) :
    a*r ≤ ν*(a*y) + a*f + c*(a*z)*(a*x) := by
  have hp := zero_le_one.trans ha
  calc
    _ ≤ a * (ν*y + f + c*z*x) := mul_le_mul_of_nonneg_left h hp
    _ = ν*(a*y) + a*f + a*(c*z*x) := by ring
    _ ≤ _ := add_le_add_right ((le_mul_of_one_le_left
          (show 0 ≤ a * (c*z*x) by positivity) ha).trans_eq (by ring)) _

theorem derivative (j : ℕ) (hj : 2 ≤ j+1) (hν : 0 ≤ ν)
    {u : ℝ → Space S} (f : ℝ → TorusL2) (g : Sobolev (j:ℝ)) (ht : f t = g.val)
    (hg : IsReal g.val) (hu : HasDerivAt u (physicalRhs S (ν/period^2) f t (u t)) t) :
    ∃ v, HasDerivAt (fun s => torus S (u s)) v t ∧
      hsNorm j v ≤ ν * hsNorm (j+2) (torus S (u t)) + hsNorm j (realization j g) +
          (4 * constant (j+1)) * hsNorm 2 (torus S (u t)) * hsNorm (j+1) (torus S (u t)) := by
  refine ⟨_,(torus S).hasFDerivAt.comp_hasDerivAt t hu,?_⟩
  simp only [torus_norm,load_norm]
  exact scale_time period_ge (mul_nonneg (by norm_num) (constant_nonneg _))
    (norm_nonneg _) (norm_nonneg _) (time_bound j hj hν (u t) f g ht hg)

end SingleControl.PeriodicQuantitative
