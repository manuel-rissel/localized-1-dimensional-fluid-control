module
public import SingleControl.PeriodicQuantitativeProductRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Closing the sharp high-order estimate uniformly over viscosity -/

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

def growth (l L c : ℝ) := 2 * L + (2/l) * (1 + c^2)

theorem growth_nonneg (hl : 0 < l) (hL : 0 ≤ L) (c : ℝ) : 0 ≤ growth l L c := by
  unfold growth
  positivity

private theorem young {r y x f c z : ℝ} (hl : 0 < l) (hν : ν ∈ Icc l L)
    (he : r + ν * (y^2 - x^2) ≤ (f + c*z*x)*y) :
    2*r + ν*y^2 ≤ growth l L c * (1+z^2) * x^2 + growth l L c * f^2 := by
  have hv := hl.trans_le hν.1
  have hL := hv.trans_le hν.2
  have h : 2 * ((f+c*z*x)*y) ≤ ν*y^2 + 2/l * (f^2 + c^2*z^2*x^2) := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hl]
    nlinarith only [sq_nonneg (f+c*z*x-l*y),sq_nonneg (f-c*z*x),
      mul_le_mul_of_nonneg_right hν.1 (show 0 ≤ l*y^2 by positivity)]
  have h₁ : 2/l ≤ growth l L c := by
    unfold growth
    nlinarith only [hL,show 0 ≤ (2/l)*c^2 by positivity]
  have h₂ : 2/l * c^2 ≤ growth l L c := by
    unfold growth
    nlinarith only [hL,show 0 ≤ (2/l) by positivity]
  have h₃ : 2*ν ≤ growth l L c := by
    unfold growth
    linarith only [hν.2,show 0 ≤ (2/l)*(1+c^2) by positivity]
  nlinarith only [he,h,mul_le_mul_of_nonneg_right h₁ (sq_nonneg f),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ z^2*x^2 by positivity),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg x)]

theorem high_ode (j : ℕ) (hj : 2 ≤ j+1) (hl : 0 < l) (hν : ν ∈ Icc l L)
    {u : ℝ → Space S} (f : ℝ → TorusL2) (g : Sobolev (j:ℝ)) (ht : f t = g.val)
    (hg : IsReal g.val) (hu : HasDerivAt u (physicalRhs S (ν/period^2) f t (u t)) t) :
    ∃ d, HasDerivAt (fun s => ‖profile (j+1) S (u s)‖^2) d t ∧
      d + ν * ‖profile (j+2) S (u t)‖^2 ≤
        growth l L (4 * constant (j+1)) * (1 + ‖profile 2 S (u t)‖^2) *
          ‖profile (j+1) S (u t)‖^2 +
        growth l L (4 * constant (j+1)) * ‖g‖^2 := by
  refine ⟨_,norm_sq_hasDerivAt ((profile (j+1) S).hasFDerivAt.comp_hasDerivAt t hu),?_⟩
  exact young hl hν (before_young j hj (u t) f g ht hg)

end SingleControl.PeriodicQuantitative
