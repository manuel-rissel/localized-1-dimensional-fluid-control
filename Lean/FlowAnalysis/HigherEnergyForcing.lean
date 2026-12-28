module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.HigherEnergySobolevBridge

@[expose] public section

/-!
# Higher energy bounds for arbitrary genuine Sobolev forcing

The force is an element of the actual Hm space and need not be supplied
with a smooth physical representative. Its derivative fields are formed
by the proved bounded maps from Hm to L2. Their actual operator bounds
give the same finite-energy forcing estimate as for smooth physical
forces, with exactly the same constants and small-parameter threshold.

The final estimate assumes a single genuine Hm time derivative and the
actual Hm perturbation equation. No differentiated equation, energy
inequality, or high-norm bound on the unknown trajectory is supplied.
Existence and the stated spatial and temporal regularity remain inputs.
-/

noncomputable section

namespace FlowAnalysis.HigherEnergyForcing

open Set TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PeriodicSobolev Periodization PhysicalStress CoreTransportSobolev
open PhysicalQuadratic ViscousProfiles BoundedDerivative HigherEnergyEvolution
open HigherEnergySobolevBridge PhysicalHighEnergy PhysicalEnergyEvolution
open SobolevDerivativeBounds FixedBackgroundEnergy StokesDerivativeEnergy

abbrev Plane := ℝ × ℝ

/-- A common actual operator bound for all derivative indices of order
at most m. Its domain is Hm and its target is L2. -/
theorem multiDerivative_norm_le_order (m : ℕ) (a : MultiIndex m)
    (f : Sobolev (m : ℝ)) :
    ‖multiDerivative m a f‖ ≤ (2 * Real.pi) ^ m * ‖f‖ := by
  apply (wordDerivative_norm_le m (coordinateIndices m a)
    (BoundedDerivative.coordinateIndices_length_le m a) f).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [Real.pi_gt_three])
      (BoundedDerivative.coordinateIndices_length_le m a)) (norm_nonneg f)

/-- The actual finite forcing pairing requires only a genuine Hm force;
no arbitrary smooth representative or supplied derivative estimate is used. -/
theorem derivative_forcing_pairing_bound (m : ℕ) (f : Sobolev (m : ℝ))
    (w : SmoothVector) :
    |∑ a : MultiIndex m,
      (inner ℂ (multiDerivative m a f) (derivativeField m w a)).re| ≤
      derivativeEnergyConstant m * ‖f‖ * ‖ofSmoothVector m w‖ := by
  calc
    _ ≤ ∑ a : MultiIndex m,
        |(inner ℂ (multiDerivative m a f) (derivativeField m w a)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : MultiIndex m,
        ((2 * Real.pi) ^ m * ‖f‖) * ((2 * Real.pi) ^ m * ‖ofSmoothVector m w‖) := by
      apply Finset.sum_le_sum
      intro a _
      apply (PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans
      exact mul_le_mul (multiDerivative_norm_le_order m a f) (derivativeField_norm_le m w a)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, derivativeEnergyConstant]
      rw [Nat.mul_comm 2 m, pow_mul]
      ring

/-- Applying the genuine bounded spatial derivative to the genuine Hm
equation gives its differentiated form with an arbitrary Sobolev force. -/
theorem differentiated_forced_equation (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (wdot f : Sobolev (m : ℝ)) (δ ν : ℝ)
    (heq : wdot + projectedMixed m U w hU hw hUp hwp +
      δ • (ν • viscousSobolev m w hw hwp) + δ • selfConvection m w hw hwp = f)
    (a : MultiIndex m) :
    multiDerivative m a wdot + differentiatedMixed m U w hU hw hUp hwp a +
      δ • (ν • differentiatedViscous m w hw hwp a) +
      δ • differentiatedSelf m w hw hwp a = multiDerivative m a f := by
  have hmap := congrArg ((multiDerivative m a).restrictScalars ℝ) heq
  simp only [map_add, map_smul] at hmap
  change multiDerivative m a wdot +
    multiDerivative m a (projectedMixed m U w hU hw hUp hwp) +
    δ • (ν • multiDerivative m a (viscousSobolev m w hw hwp)) +
    δ • multiDerivative m a (selfConvection m w hw hwp) = multiDerivative m a f at hmap
  simpa only [multiDerivative_projectedMixed, multiDerivative_viscousSobolev,
    multiDerivative_selfConvection] using hmap

/-- Every spatial pairing used here is already proved for the actual
operators; the forcing pairing follows from its Hm norm and bounded
derivative maps. The result is derived from the original Hm equation. -/
theorem forced_high_pairing_bound (m : ℕ) (hm : 4 ≤ m) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hUd : ∀ p, divergence U p = 0) (hwd : ∀ p, divergence w p = 0)
    (wdot f : Sobolev (m : ℝ)) {δ ν : ℝ} (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (heq : wdot + projectedMixed m U w hU hw hUp hwp +
      δ • (ν • viscousSobolev m w hw hwp) + δ • selfConvection m w hw hwp = f) :
    2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (multiDerivative m a wdot)
          (derivativeField m (ofPeriodicPlanar w hw hwp) a)).re ≤
      2 * backgroundCoefficient m ‖planarSobolev (m + 3) U hU hUp‖ *
          ‖planarSobolev m w hw hwp‖ ^ 2 +
        2 * δ * cubicCoefficient m * ‖planarSobolev m w hw hwp‖ ^ 3 +
        2 * ‖planarSobolev m w hw hwp‖ * forcingCoefficient m ‖f‖ := by
  have h := finite_energy_pairing_bound
    (derivativeField m (ofPeriodicPlanar w hw hwp)) (fun a => multiDerivative m a wdot)
    (differentiatedMixed m U w hU hw hUp hwp)
    (differentiatedViscous m w hw hwp) (differentiatedSelf m w hw hwp)
    (fun a => multiDerivative m a f) hδ hν
    (differentiated_forced_equation m U w hU hw hUp hwp wdot f δ ν heq)
    (fixed_background_derivative_energy_bound m U w hU hw hUp hwp hUd hwd)
    (physical_derivativeField_viscous_pairing_nonneg m w hw hwp)
    (selfConvectionDerivativePairing_bound m hm w hw hwp hwd)
    (derivative_forcing_pairing_bound m f (ofPeriodicPlanar w hw hwp))
  have hs := mul_le_mul_of_nonneg_left h (energyScale_nonneg m)
  convert hs using 1
  · ring
  · unfold backgroundCoefficient cubicCoefficient forcingCoefficient planarSobolev
    ring

theorem forced_high_riccati_bound (m : ℕ) (hm : 4 ≤ m) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hUd : ∀ p, divergence U p = 0) (hwd : ∀ p, divergence w p = 0)
    (wdot f : Sobolev (m : ℝ)) {δ ν D F : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hν : 0 ≤ ν) (hD : 0 ≤ D)
    (hbackground : ‖planarSobolev (m + 3) U hU hUp‖ ≤ D) (hforcing : ‖f‖ ≤ F)
    (heq : wdot + projectedMixed m U w hU hw hUp hwp +
      δ • (ν • viscousSobolev m w hw hwp) + δ • selfConvection m w hw hwp = f) :
    2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (multiDerivative m a wdot)
          (derivativeField m (ofPeriodicPlanar w hw hwp) a)).re ≤
      linearCoefficient m D * energyEnvelope m w hw hwp +
        δ * cubicCoefficient m * (energyEnvelope m w hw hwp) ^ 2 +
        (forcingCoefficient m F) ^ 2 := by
  have hp := forced_high_pairing_bound m hm U w hU hw hUp hwp hUd hwd wdot f hδ.1 hν heq
  have hcontrols := energyEnvelope_controls_norm m w hw hwp
  have hA := backgroundCoefficient_nonneg m hD
  have hAm : backgroundCoefficient m ‖planarSobolev (m + 3) U hU hUp‖ ≤
      backgroundCoefficient m D := by
    unfold backgroundCoefficient
    exact mul_le_mul_of_nonneg_left hbackground
      (mul_nonneg (mul_nonneg (energyScale_nonneg m) (Nat.cast_nonneg _))
        (backgroundEnergyConstant_nonneg m))
  have hFm : forcingCoefficient m ‖f‖ ≤ forcingCoefficient m F := by
    unfold forcingCoefficient
    exact mul_le_mul_of_nonneg_left hforcing
      (mul_nonneg (energyScale_nonneg m) (derivativeEnergyConstant_nonneg m))
  have hpairing : 2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (multiDerivative m a wdot)
          (derivativeField m (ofPeriodicPlanar w hw hwp) a)).re ≤
      2 * backgroundCoefficient m D * energyEnvelope m w hw hwp +
        2 * δ * cubicCoefficient m * ‖planarSobolev m w hw hwp‖ ^ 3 +
        2 * ‖planarSobolev m w hw hwp‖ * forcingCoefficient m F := by
    apply hp.trans
    gcongr
  exact ScaledEstimates.cubic_pairing_to_riccati (planarSobolev m w hw hwp)
    (cubicCoefficient_nonneg m) hδ hcontrols hpairing

/-- The same explicit uniform high bound and positive small-parameter
threshold hold for an arbitrary genuine Hm force. The force needs no
chosen smooth physical representative. Only one actual Hm equation and
one actual Hm-valued time derivative are assumed. -/
theorem physical_high_norm_le_of_forced_sobolev_equation (m : ℕ) (hm : 4 ≤ m)
    (U w : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot f : ℝ → Sobolev (m : ℝ)) {D F M₀ δ ν : ℝ}
    (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hsmall : δ ≤ smallParameterThreshold m D F M₀)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev (m + 3) (U t) (hU t) (hUp t)‖ ≤ D)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w r) (hw r) (hwp r)) (wdot t) t)
    (hstart : ‖planarSobolev m (w 0) (hw 0) (hwp 0)‖ ≤ M₀)
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      wdot t + projectedMixed m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t) +
        δ • (ν • viscousSobolev m (w t) (hw t) (hwp t)) +
        δ • selfConvection m (w t) (hw t) (hwp t) = f t)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1, ‖f t‖ ≤ F) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev m (w t) (hw t) (hwp t)‖ ≤ uniformHighBound m D F M₀ := by
  let z : ℝ → Sobolev (m : ℝ) := fun t => planarSobolev m (w t) (hw t) (hwp t)
  let y : ℝ → ℝ := fun t => energyEnvelope m (w t) (hw t) (hwp t)
  let d : ℝ → ℝ := fun t => 2 * energyScale m * ∑ a : MultiIndex m,
    (inner ℂ (multiDerivative m a (wdot t))
      (derivativeField m (ofPeriodicPlanar (w t) (hw t) (hwp t)) a)).re
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (d t) t := by
    intro t ht
    apply energyEnvelope_hasDerivAt m w hw hwp (fun a => multiDerivative m a (wdot t)) t
    intro a
    exact hasDerivAt_derivativeField_of_planarSobolev m a w hw hwp (htime t ht)
  have hy : ContinuousOn y (Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hslope : ScaledEstimates.RightSlopeBound y d :=
    ScaledEstimates.rightSlopeBound_of_hasDerivAt (fun t ht => hd t ⟨ht.1, ht.2.le⟩)
  have hδunit : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨hδ, hsmall.trans (smallParameterThreshold_le_one m hD F M₀)⟩
  have hstartE : y 0 ≤ initialEnergyBound m M₀ := by
    apply (energyEnvelope_le_norm_sq m (w 0) (hw 0) (hwp 0)).trans
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM₀).mpr hstart)
      (mul_nonneg (energyScale_nonneg m) (derivativeEnergyConstant_nonneg m))
  have henergy : ∀ t ∈ Ico (0 : ℝ) 1,
      d t ≤ linearCoefficient m D * y t + δ * cubicCoefficient m * (y t) ^ 2 +
        (forcingCoefficient m F) ^ 2 := by
    intro t ht
    exact forced_high_riccati_bound m hm (U t) (w t) (hU t) (hw t) (hUp t) (hwp t)
      (hUd t) (hwd t) (wdot t) (f t) hδunit hν hD
      (hbackground t ht) (hforcing t ht) (heq t ht)
  exact ScaledEstimates.norm_le_of_high_energy (u := z) hy hslope
    (initialEnergyBound_nonneg m M₀) (linearCoefficient_nonneg m hD)
    (cubicCoefficient_nonneg m) (sq_nonneg _) hδ hstartE hsmall henergy
    (fun t _ => energyEnvelope_controls_norm m (w t) (hw t) (hwp t))

end FlowAnalysis.HigherEnergyForcing
