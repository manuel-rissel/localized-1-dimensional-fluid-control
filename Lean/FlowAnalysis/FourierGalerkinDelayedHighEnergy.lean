module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinHighEnergy
public import FlowAnalysis.FourierGalerkinFreeSmoothing
public import FlowAnalysis.DelayedCoefficientEnergyBounds

@[expose] public section

/-!
# Higher free Galerkin energies after a positive delay

An integral Hm estimate controls both the coefficient and the average
derivative energy in the actual order-m equation. The delayed Gronwall
estimate therefore gives uniform Hm and integral H(m+1), without using
the order-m initial energy. This is the induction step for smoothing
from a bounded set of actual L2 initial states.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinDelayedHighEnergy

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinEvolution
open FourierGalerkinHighEnergy PhysicalHighBootstrap SobolevDerivativeBounds
open DissipationSobolevBridge SobolevLens FourierSobolevEnergy

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

attribute [local instance] FourierGalerkinSobolevBase.fastModule
  FourierGalerkinSobolevBase.fastNormed FourierGalerkinSobolevBase.fastMulAction
  FourierGalerkinSobolevBase.fastDistribMulAction
  FourierGalerkinHighEnergy.fastSMul FourierGalerkinHighEnergy.fastBoundedSMul
  FourierGalerkinHighEnergy.fastContinuousSMul

theorem energy_le_norm_sq (m : ℕ) (u : SmoothField) :
    energy m u ≤ derivativeEnergyConstant m * ‖realize m u‖ ^ 2 :=
  derivative_energy_le_norm_sq m (ofPeriodicPlanar u (smooth u) (periodic u))

def delayedEnergyBudget (m : ℕ) (ν a b c J : ℝ) : ℝ :=
  DelayedCoefficientEnergyBounds.delayedBound a b c (rateConstant m ν)
    (integralConstant m ν) 0 (derivativeEnergyConstant m * J) J

def delayedDissipationBudget (m : ℕ) (ν a b c J : ℝ) : ℝ :=
  ContinuousCoefficientEnergyBounds.dissipationBudget c b (rateConstant m ν)
    (integralConstant m ν) 0 (delayedEnergyBudget m ν a b c J) J ν

def delayedNextBudget (m : ℕ) (ν a b c J : ℝ) : ℝ :=
  coercivityConstant m * ((b - c) * delayedEnergyBudget m ν a b c J +
    delayedDissipationBudget m ν a b c J)

theorem delayedEnergyBudget_nonneg (m : ℕ) {ν a b c J : ℝ}
    (hac : a ≤ c) (hJ : 0 ≤ J) : 0 ≤ delayedEnergyBudget m ν a b c J :=
  DelayedCoefficientEnergyBounds.delayedBound_nonneg hac
    (mul_nonneg (derivativeEnergyConstant_nonneg m) hJ) le_rfl

theorem delayedNextBudget_nonneg (m : ℕ) {ν a b c J : ℝ} (hν : 0 < ν)
    (hac : a ≤ c) (hcb : c ≤ b) (hJ : 0 ≤ J) :
    0 ≤ delayedNextBudget m ν a b c J := by
  apply mul_nonneg (coercivityConstant_pos m).le
  apply add_nonneg
  · exact mul_nonneg (sub_nonneg.mpr hcb) (delayedEnergyBudget_nonneg m hac hJ)
  · exact ContinuousCoefficientEnergyBounds.dissipationBudget_nonneg hcb
      (rateConstant_nonneg m hν) (integralConstant_nonneg m hν) le_rfl
      (delayedEnergyBudget_nonneg m hac hJ) hJ hν

theorem delayed_budgets_of_integral (S : Finset Frequency) (m : ℕ) (hm : 2 ≤ m)
    {ν a b c : ℝ} (hν : 0 < ν) (hac : a < c) (hcb : c ≤ b)
    {u : ℝ → Space S}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t)
    (J : ℝ) (hJ : 0 ≤ J)
    (hbudget : (∫ t in a..b, ‖realize m (field S (u t))‖ ^ 2) ≤ J) :
    (∀ t ∈ Icc c b, energy m (field S (u t)) ≤ delayedEnergyBudget m ν a b c J) ∧
    (∫ t in c..b, ‖realize (m + 1) (field S (u t))‖ ^ 2) ≤
      delayedNextBudget m ν a b c J := by
  have hab := hac.le.trans hcb
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hEc : ContinuousOn (fun t => energy m (field S (u t))) (Icc a b) :=
    (energy_continuous S m).comp_continuousOn hc
  have hDc : ContinuousOn (fun t => dissipation m (field S (u t))) (Icc a b) :=
    (dissipation_continuous S m).comp_continuousOn hc
  have hqc : ContinuousOn (fun t => ‖realize m (field S (u t))‖ ^ 2) (Icc a b) :=
    ((realizeMap S m).continuous.comp_continuousOn hc).norm.pow 2
  have hEcI := hEc.intervalIntegrable_of_Icc (μ := volume) hab
  have hqcI := hqc.intervalIntegrable_of_Icc (μ := volume) hab
  have henergy : (∫ t in a..b, energy m (field S (u t))) ≤ derivativeEnergyConstant m * J := by
    calc
      _ ≤ ∫ t in a..b, derivativeEnergyConstant m * ‖realize m (field S (u t))‖ ^ 2 :=
        intervalIntegral.integral_mono_on hab hEcI (hqcI.const_mul _)
          (fun t _ => energy_le_norm_sq m (field S (u t)))
      _ = derivativeEnergyConstant m * ∫ t in a..b, ‖realize m (field S (u t))‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (derivativeEnergyConstant_nonneg m)
  have hu' : ∀ t ∈ Icc a b, HasDerivWithinAt u
      (physicalRhs S ν (fun _ => (realize 0 (0 : SmoothField)).val) t (u t)) (Icc a b) t := by
    have hz : (realize 0 (0 : SmoothField)).val = (0 : TorusL2) := by
      rw [(realize 0).map_zero]
      rfl
    simpa only [hz, Pi.zero_def] using hu
  have hd := energy_derivative_bound S m hm hν (fun _ => (0 : SmoothField)) hu' 0
    (fun _ _ => by simp only [map_zero, norm_zero, le_refl])
  have hineq (t : ℝ) (ht : t ∈ Ioo a b) :
      energyRate m ν (field S (u t)) 0 + ν * dissipation m (field S (u t)) ≤
        (rateConstant m ν + integralConstant m ν * ‖realize m (field S (u t))‖ ^ 2) *
          energy m (field S (u t)) + 0 := by
    simpa only [forceBudget, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hd t ht).2
  have hE := DelayedCoefficientEnergyBounds.delayed_energy_le hac hcb
    (rateConstant_nonneg m hν) (integralConstant_nonneg m hν) le_rfl
    (mul_nonneg (derivativeEnergyConstant_nonneg m) hJ) hν.le hEc hqc
    (fun t _ => energy_nonneg m _) (fun t _ => dissipation_nonneg m _)
    (fun t _ => sq_nonneg _) (fun t ht => (hd t ht).1) hineq henergy hbudget
  have hD := DelayedCoefficientEnergyBounds.delayed_dissipation_integral_le hac hcb
    (rateConstant_nonneg m hν) (integralConstant_nonneg m hν) le_rfl
    (mul_nonneg (derivativeEnergyConstant_nonneg m) hJ) hν hEc hDc hqc
    (fun t _ => energy_nonneg m _) (fun t _ => dissipation_nonneg m _)
    (fun t _ => sq_nonneg _) (fun t ht => (hd t ht).1) hineq henergy hbudget
  refine ⟨hE, ?_⟩
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have hEi := (hEc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hcb
  have hDi := (hDc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hcb
  have hnextc : ContinuousOn (fun t => ‖realize (m + 1) (field S (u t))‖ ^ 2) (Icc c b) :=
    ((realizeMap S (m + 1)).continuous.comp_continuousOn (hc.mono hsub)).norm.pow 2
  have hEI : (∫ t in c..b, energy m (field S (u t))) ≤
      (b - c) * delayedEnergyBudget m ν a b c J := by
    calc
      _ ≤ ∫ _ in c..b, delayedEnergyBudget m ν a b c J :=
        intervalIntegral.integral_mono_on hcb hEi intervalIntegrable_const hE
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hpoint := intervalIntegral.integral_mono_on hcb
    (hnextc.intervalIntegrable_of_Icc (μ := volume) hcb)
    ((hEi.add hDi).const_mul (coercivityConstant m))
    (fun t _ => next_norm_sq_le m (field S (u t)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hEi hDi] at hpoint
  exact hpoint.trans (mul_le_mul_of_nonneg_left (add_le_add hEI hD) (coercivityConstant_pos m).le)

end FlowAnalysis.FourierGalerkinDelayedHighEnergy
