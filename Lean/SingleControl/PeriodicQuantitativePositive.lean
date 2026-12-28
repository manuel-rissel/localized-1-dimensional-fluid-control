module
public import SingleControl.PeriodicQuantitativeResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dissipative comparison at every positive order -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}
open TorusSobolev TorusFourier
open TorusSmooth SmoothSobolev SobolevLens PhysicalStress PhysicalForcedReference
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes)
open PeriodicSobolev PhysicalHighBootstrap HigherEnergyEvolution
open BoundedDerivative HigherEnergySobolevBridge FourierSobolevEnergy
open SobolevDerivativeBounds PhysicalQuadratic PhysicalSobolevLowering
open ControlFoundations ControlFoundations.ForcedHighCauchy
open ControlFoundations.ForcedHighBounds (diffusion diffusion_pos)
open PhysicalPulseBounds (viscousConstant)

theorem high_budget (hl : 0 < l) (hν : l ≤ ν) (j : ℕ) (w F : SmoothField) :
    2 * forcePairing j w F - 2 * ν * dissipation j w +
      diffusion j l * size (j+1) w ≤
      (2*l) * energy j w + kappa j l * ‖realize (j-1) F‖ ^ 2 := by
  have hd := mul_le_mul_of_nonneg_left (next_norm_sq_le j w) (diffusion_pos j hl).le
  rw [← mul_assoc,diffusion,div_mul_cancel₀ _
    (DissipationSobolevBridge.coercivityConstant_pos j).ne'] at hd
  unfold kappa diffusion size
  linarith only [hd,ForcedStability.force_absorption j hl w F,
    mul_nonneg hl.le (add_nonneg (energy_nonneg j w) (dissipation_nonneg j w)),
    mul_le_mul_of_nonneg_right hν (dissipation_nonneg j w)]

theorem residual_estimate (hj : 1 ≤ j) (ν μ : ℝ) (u v f g : SmoothField) :
    ‖realize (j-1) (ForcedHighCauchy.residual u v f (adjusted ν μ v g))‖ ^ 2 ≤
      4 * (productCost j)^2 * energyScale j * energy j (u-v) * weight j u v +
      4 * gap (j-1) f g + 4 * viscousConstant ^ 2 * (ν-μ)^2 * weight j u v := by
  have hd : gap j u v ≤ energyScale j * energy j (u-v) := by
    rw [gap_eq]
    exact norm_sq_le_energy j (u-v)
  have he := residual_small hj u v f (adjusted ν μ v g) le_rfl
  rw [mul_pow] at he
  change _ ≤ 2 * _ + 4 * ((productCost j)^2 * gap j u v) * weight j u v at he
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (sq_nonneg (productCost j))) (weight_nn j u v)
  linarith only [gap_adjusted hj ν μ u v f g,he,hc]

def positive (hj : 1 ≤ j) (hl : 0 < l) (L : ℝ) : Comparison j l L where
  d := diffusion j l
  a := 2*l
  c := kappa j l * 4 * (productCost j)^2 * energyScale j
  r := kappa j l * 4
  q := kappa j l * 4 * viscousConstant^2
  k := energyScale j
  p := derivativeEnergyConstant j
  hd := diffusion_pos j hl
  ha := by positivity
  hc := mul_nonneg (mul_nonneg (mul_nonneg (kappa_nonneg j hl) (by norm_num))
    (sq_nonneg _)) (energyScale_nonneg _)
  hr := mul_nonneg (kappa_nonneg j hl) (by norm_num)
  hq := mul_nonneg (mul_nonneg (kappa_nonneg j hl) (by norm_num)) (sq_nonneg _)
  hk := energyScale_nonneg _
  hp := derivativeEnergyConstant_nonneg _
  E := energy j
  nonneg := energy_nonneg j
  lower := norm_sq_le_energy j
  upper := fun w => derivative_energy_le_norm_sq j (ofPeriodicPlanar w (smooth _) (periodic _))
  law := by
    intro ν μ T hν _ u v t ht
    refine ⟨_,difference_derivative j u v ht,?_⟩
    rw [gap_eq (j+1)]
    let w := u.state t - v.state t
    let F := ForcedHighCauchy.residual (u.state t) (v.state t) (field u.force t)
      (adjusted ν μ (v.state t) (field v.force t))
    refine (high_budget hl hν.1 j w F).trans ?_
    have he := mul_le_mul_of_nonneg_left (residual_estimate hj ν μ (u.state t) (v.state t)
      (field u.force t) (field v.force t)) (kappa_nonneg j hl)
    unfold w F
    linarith only [he]

end SingleControl.PeriodicQuantitative
