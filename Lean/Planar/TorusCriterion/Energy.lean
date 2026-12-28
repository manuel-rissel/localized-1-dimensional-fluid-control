module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Insert
public import Planar.FourierControl.Graph

/-! # Stability of the linearized evolution in the generating norm -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open PeriodicSobolev BoundedDerivative SobolevLens SmoothSobolev
open HigherEnergyEvolution HigherEnergyForcing DerivativeEnergyNorm
open HigherEnergySobolevBridge FixedBackgroundEnergy CoreTransportSobolev

theorem mixed_pairing (m : ℕ) {U w : SmoothField} {M : ℝ} (hM : 0 ≤ M)
    (hU : U ∈ solenoidalFields) (hw : w ∈ solenoidalFields)
    (hbg : ‖realize (m+3) U‖ ≤ M) :
    2 * energyScale m * (∑ a : MultiIndex m, (inner ℂ (multiDerivative m a
      (-projectedMixed m U w (smooth _) (smooth _) (periodic _) (periodic _)))
      (derivativeField m (ofPeriodicPlanar w (smooth _) (periodic _)) a)).re) ≤
      2 * backgroundCoefficient m M * energyNorm m (realize m w) ^ 2 := by
  let b := backgroundDerivativePairing m U w (smooth _) (smooth _) (periodic _) (periodic _)
  have h : (∑ a : MultiIndex m, (inner ℂ (multiDerivative m a
      (-projectedMixed m U w (smooth _) (smooth _) (periodic _) (periodic _)))
      (derivativeField m (ofPeriodicPlanar w (smooth _) (periodic _)) a)).re) = -b := by
    unfold b backgroundDerivativePairing
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_neg,multiDerivative_projectedMixed,inner_neg_left,Complex.neg_re]
    rfl
  rw [h]
  have hQ := fixed_background_derivative_energy_bound m U w (smooth _) (smooth _)
    (periodic _) (periodic _) hU hw
  have hq : -b ≤ (Fintype.card (MultiIndex m) : ℝ) * backgroundEnergyConstant m *
      M * ‖realize m w‖ ^ 2 := by
    refine ((neg_le_abs b).trans hQ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbg
      (mul_nonneg (Nat.cast_nonneg _) (backgroundEnergyConstant_nonneg _))) (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left hq (energyScale_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_realize_le_energyNorm m w) 2) (backgroundCoefficient_nonneg m hM)
  unfold backgroundCoefficient at *
  linarith only [h₁,h₂]

variable {Y W : ℝ → SmoothField} {s S M : ℝ}

/-- Energy stability at any integral order, in particular at the
order one used in the definition of the generated space. -/
theorem linear_bound (m : ℕ) (hw : Linearized Y s S W) (hs : s ≤ S)
    (hy : ∀ t ∈ Icc s S, Y t ∈ solenoidalFields)
    (hM : 0 ≤ M) (hb : ∀ t ∈ Icc s S, ‖realize (m+3) (Y t)‖ ≤ M) :
    ‖realize m (W S)‖^2 ≤ Real.exp (2 * backgroundCoefficient m M * (S-s)) *
      energyNorm m (realize m (W s)) ^ 2 := by
  let E := fun t => energyNorm m (realize m (W t)) ^ 2
  have hE : ContinuousOn E (Icc s S) :=
    ((energyNorm_continuous m).comp_continuousOn
      (show ContinuousOn (fun t => realize m (W t)) (Icc s S) from
        fun t ht => (hw.deriv m t ht).continuousAt.continuousWithinAt)).pow 2
  have henergy (t : ℝ) (ht : t ∈ Icc s S) :
      HasDerivAt E (deriv E t) t ∧ deriv E t ≤ 2 * backgroundCoefficient m M * E t + 0 := by
    let d := -projectedMixed m (Y t) (W t) (smooth _) (smooth _) (periodic _) (periodic _)
    have he := energyEnvelope_hasDerivAt m (fun a => ((W a : SmoothField) : (ℝ × ℝ) → ℝ × ℝ))
      (fun a => smooth _) (fun a => periodic _)
      (fun a => multiDerivative m a d) t
      (fun a => hasDerivAt_derivativeField_of_planarSobolev m a
        (fun r => ((W r : SmoothField) : (ℝ × ℝ) → ℝ × ℝ)) (fun r => smooth _)
        (fun r => periodic _) (hw.deriv m t ht))
    have he' : HasDerivAt E (2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (multiDerivative m a d)
          (derivativeField m (ofPeriodicPlanar (W t) (smooth _) (periodic _)) a)).re) t := by
      simpa only [E,energyNorm_realize_sq] using he
    rw [he'.deriv,add_zero]
    exact ⟨he',mixed_pairing m hM (hy t ht) (hw.sol t ht) (hb t ht)⟩
  have hg := FiniteSwitchInhomogeneousGronwall.endpoint_le ∅ hs
    (mul_nonneg zero_le_two (backgroundCoefficient_nonneg m hM)) le_rfl hE
    (f' := deriv E) (fun t ht _ => (henergy t (Ioo_subset_Icc_self ht)).1)
    (fun t ht _ => (henergy t (Ioo_subset_Icc_self ht)).2)
  rw [zero_mul,add_zero] at hg
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_realize_le_energyNorm m _) 2).trans hg

end Planar.TorusCriterion
