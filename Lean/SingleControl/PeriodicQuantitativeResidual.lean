module
public import SingleControl.PeriodicQuantitativeComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The Stokes equation for differences at unequal viscosities -/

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

variable {r : ℝ}

def productCost (j : ℕ) :=
  if j = 1 then Planar.Periodic.OrderOne.productBound else convectionBound j

theorem residual_small {j : ℕ} (hj : 1 ≤ j) (u v f g : SmoothField)
    (hr : ‖realize j u - realize j v‖ ≤ r) :
    ‖realize (j-1) (ForcedHighCauchy.residual u v f g)‖ ^ 2 ≤
      2 * ‖realize (j-1) f - realize (j-1) g‖ ^ 2 +
      4 * (productCost j * r) ^ 2 * (‖realize (j+1) u‖ ^ 2 + ‖realize (j+1) v‖ ^ 2) := by
  have hi : ‖realize (j-1) (interaction u v)‖ ≤
      productCost j * (‖realize (j+1) u‖ + ‖realize (j+1) v‖) * r := by
    rw [← map_sub] at hr
    by_cases he : j = 1
    · subst j
      exact (Planar.Periodic.OrderOne.interaction_bound u v).trans
        (mul_le_mul_of_nonneg_left hr (mul_nonneg Planar.Periodic.OrderOne.productBound_nonneg
          (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    have hl (w : SmoothField) : ‖realize j w‖ ≤ ‖realize (j+1) w‖ := by
      have h := lowerNat_norm_le j (j+1) (by omega) (realize (j+1) w)
      rwa [lowerNat_realize j (j+1) _ w] at h
    rw [productCost, ite_eq_right he]
    exact (interaction_bound j (by omega) u v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hl u) (hl v)) (convectionBound_nonneg j))
        hr (norm_nonneg _) (mul_nonneg (convectionBound_nonneg j)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  rw [ForcedHighCauchy.residual, map_sub, map_sub]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
    (le_refl ‖realize (j-1) f - realize (j-1) g‖) hi)) 2
  linarith only [h, sq_nonneg (‖realize (j-1) f - realize (j-1) g‖ -
    productCost j * (‖realize (j+1) u‖ + ‖realize (j+1) v‖) * r),
    sq_nonneg (productCost j * (‖realize (j+1) u‖ - ‖realize (j+1) v‖) * r)]

/-- The Stokes equation for the difference, with convection included in its drive. -/
theorem difference_derivative (j : ℕ) (u : Reference ν T) (v : Reference μ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let w := fun s => u.state s - v.state s
    let F := ForcedHighCauchy.residual (u.state t) (v.state t) (field u.force t)
      (adjusted ν μ (v.state t) (field v.force t))
    HasDerivAt (fun s => energy j (w s))
      (2 * forcePairing j (w t) F - 2 * ν * dissipation j (w t)) t := by
  intro w F
  let d := rhs j ν (u.state t) (field u.force t) - rhs j ν (v.state t) (adjusted ν μ (v.state t) (field v.force t))
  have hd : HasDerivAt (fun s => realize j (w s)) d t := by
    have hv := v.hasDerivAt j t ht
    rw [adjusted_rhs j ν μ _ _ (v.divergence t ht)] at hv
    simpa only [w,map_sub,Pi.sub_def] using (u.hasDerivAt j t ht).sub hv
  have hw : ∀ p, divergence (w t : (ℝ × ℝ) → ℝ × ℝ) p = 0 := by
    intro p
    rw [show w t = u.state t - v.state t from rfl, ShiftedRemainderFromFree.divergence_sub,
      u.divergence t ht, v.divergence t ht, sub_zero]
  have he : d = rhs j ν (w t) F + selfConvection j (w t) (smooth _) (periodic _) := by
    change d = projection (j : ℝ) (realize j F) - ν • stokes j (w t) -
      selfConvection j (w t) (smooth _) (periodic _) + _
    rw [sub_add_cancel]
    exact residual_equation j ν _ _ _ _
  have h := derivativeEnergy_hasDerivAt j
    (fun s => ofPeriodicPlanar (w s) (smooth _) (periodic _))
    (fun a => multiDerivative j a d) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev j a
      (fun s => (w s : (ℝ × ℝ) → ℝ × ℝ)) (fun _ => smooth _) (fun _ => periodic _) hd)
  simp only [he, map_add, multiDerivative_selfConvection, inner_add_left, Complex.add_re,
    Finset.sum_add_distrib, mul_add] at h
  change HasDerivAt (fun s => energy j (w s))
    (energyRate j ν (w t) F + 2 * nonlinearPairing j (w t)) t at h
  rw [energyRate_eq _ _ _ _ hw] at h
  convert h using 1
  ring

def kappa (j : ℕ) (ν : ℝ) := derivativeEnergyConstant j / ν

theorem kappa_nonneg (j : ℕ) (hν : 0 < ν) : 0 ≤ kappa j ν :=
  div_nonneg (derivativeEnergyConstant_nonneg _) hν.le


theorem gap_adjusted {j : ℕ} (hj : 1 ≤ j) (ν μ : ℝ) (u v f g : SmoothField) :
    ‖realize (j-1) f - realize (j-1) (adjusted ν μ v g)‖ ^ 2 ≤
    2 * gap (j-1) f g + 2 * viscousConstant ^ 2 * (ν-μ)^2 * weight j u v := by
  have hl : ‖realize (j-1) (PhysicalTranslatedControl.laplacianField v)‖ ≤
      viscousConstant * ‖realize (j+1) v‖ := by
    have h := PhysicalDriftLipschitz.stokes_norm_le (j-1) v
    rw [show j-1+2 = j+1 by omega] at h
    exact h
  rw [adjusted,map_add,map_smul,← sub_sub]
  have hd := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
    (realize (j-1) f - realize (j-1) g)
    ((ν-μ) • realize (j-1) (PhysicalTranslatedControl.laplacianField v))) 2
  refine hd.trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hq := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow] at hq
  have he := mul_le_mul_of_nonneg_left hq (sq_nonneg (ν-μ))
  have h₀ : ∀ a b : ℝ, (a+b)^2 ≤ 2*a^2 + 2*b^2 := fun a b => by nlinarith [sq_nonneg (a-b)]
  refine (h₀ _ _).trans ?_
  rw [mul_pow,sq_abs]
  unfold gap weight size
  linarith only [he,mul_nonneg (sq_nonneg (ν-μ)) (mul_nonneg (sq_nonneg viscousConstant)
    (sq_nonneg ‖realize (j+1) u‖))]

end SingleControl.PeriodicQuantitative
