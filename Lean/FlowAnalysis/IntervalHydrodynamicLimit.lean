module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.HydrodynamicHighLimit

@[expose] public section

/-!
# Hydrodynamic convergence on the actual rescaled solution interval

The physical trajectories need be solenoidal only for times in [0,1].
Each physical energy pairing is invoked at a time belonging to that
interval; no all-real-time divergence extension or backward solution
is supplied. The genuine derivative, small-residual estimate, higher
energy bootstrap, and Fourier interpolation are the same established
physical arguments with their actual time domains made explicit.

The final convergence theorem derives the unknown nonlinear high bound
from the genuine high-order equation. Its remaining bounds concern only
fixed background/reference/source data. Standard solution existence and
the stated temporal regularity are explicit inputs.
-/

noncomputable section

namespace FlowAnalysis.IntervalHydrodynamicLimit

open Filter Set
open scoped Topology
open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PeriodicSobolev Periodization PhysicalStress CoreTransportSobolev
open PhysicalQuadratic ViscousProfiles BoundedDerivative HigherEnergyEvolution
open HigherEnergySobolevBridge PhysicalHighEnergy PhysicalEnergyEvolution
open SobolevDerivativeBounds FixedBackgroundEnergy StokesDerivativeEnergy
open HigherEnergyForcing PhysicalScaling PhysicalEnergy PhysicalPulseBounds
open HydrodynamicError SobolevInterpolation SobolevScale HydrodynamicSobolev

abbrev Plane := ℝ × ℝ

/-- The actual physical estimate with solenoidality required only on the solution interval. -/
theorem physical_high_norm_le_of_forced_sobolev_equation (m : ℕ) (hm : 4 ≤ m)
    (U w : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t) p = 0)
    (hwd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (w t) p = 0)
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
      (hUd t ⟨ht.1, ht.2.le⟩) (hwd t ⟨ht.1, ht.2.le⟩) (wdot t) (f t) hδunit hν hD
      (hbackground t ht) (hforcing t ht) (heq t ht)
  exact ScaledEstimates.norm_le_of_high_energy (u := z) hy hslope
    (initialEnergyBound_nonneg m M₀) (linearCoefficient_nonneg m hD)
    (cubicCoefficient_nonneg m) (sq_nonneg _) hδ hstartE hsmall henergy
    (fun t _ => energyEnvelope_controls_norm m (w t) (hw t) (hwp t))

/-- The actual physical estimate with solenoidality required only on the solution interval. -/
theorem linearized_norm_error_le (m : ℕ) (U w : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t) p = 0)
    (hwd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (w t) p = 0)
    (wdot g : ℝ → TorusL2) {D K σ : ℝ}
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => (planarSobolev m (w r) (hw r) (hwp r)).val) (wdot t) t)
    (hstart : (planarSobolev m (w 0) (hw 0) (hwp 0)).val = 0)
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      wdot t + (projectedMixed m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t)).val = g t)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1, ‖g t‖ ≤ σ * K) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(planarSobolev m (w t) (hw t) (hwp t)).val‖ ≤
        σ * ScaledEstimates.errorConstant (4 * D + 1) (K ^ 2) := by
  let z : ℝ → TorusL2 := fun t => (planarSobolev m (w t) (hw t) (hwp t)).val
  let E : ℝ → ℝ := fun t => ‖z t‖ ^ 2
  let d : ℝ → ℝ := fun t => 2 * (inner ℂ (wdot t) (z t)).re
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt E (d t) t :=
    fun t ht => norm_sq_hasDerivAt (htime t ht)
  have hE : ContinuousOn E (Icc (0 : ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hslope : ScaledEstimates.RightSlopeBound E d :=
    ScaledEstimates.rightSlopeBound_of_hasDerivAt (fun t ht => hd t ⟨ht.1, ht.2.le⟩)
  have henergy : ∀ t ∈ Ico (0 : ℝ) 1,
      d t ≤ (4 * D + 1) * E t + σ ^ 2 * K ^ 2 := by
    intro t ht
    have hp := linearized_energy_derivative_bound m (U t) (w t) (hU t) (hw t)
      (hUp t) (hwp t) (hUd t ⟨ht.1, ht.2.le⟩) (hwd t ⟨ht.1, ht.2.le⟩) (wdot t) (g t) (heq t ht)
    have hg : ‖g t‖ ^ 2 ≤ σ ^ 2 * K ^ 2 := by
      simpa only [mul_pow] using
        (sq_le_sq₀ (norm_nonneg (g t)) (mul_nonneg hσ hK)).mpr (hforcing t ht)
    have hcoef : (4 * derivativeBound (U t) + 1) * ‖z t‖ ^ 2 ≤
        (4 * D + 1) * ‖z t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hbackground t ht]) (sq_nonneg _)
    exact hp.trans (add_le_add hcoef hg)
  have hb := ScaledEstimates.norm_error_le_of_energy
    (u := z) (v := fun _ => 0) (E := E) (d := d)
    hE hslope (by positivity : 0 ≤ 4 * D + 1) (sq_nonneg K) hσ
    (by change ‖(planarSobolev m (w 0) (hw 0) (hwp 0)).val‖ ^ 2 ≤ 0
        rw [hstart, norm_zero, zero_pow (by norm_num : 2 ≠ 0)])
    (fun _ _ => by simp only [sub_zero]; exact le_rfl) henergy
  intro t ht
  simpa only [sub_zero] using hb t ht

/-- The actual physical estimate with solenoidality required only on the solution interval. -/
theorem hydrodynamic_L2_error_le (m : ℕ) (U w v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t) p = 0)
    (hwd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (w t) p = 0)
    (hvd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (v t) p = 0)
    (wdot vdot g : ℝ → Sobolev (m : ℝ)) {D M δ ν : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hwt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w r) (hw r) (hwp r)) (wdot t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : planarSobolev m (w 0) (hw 0) (hwp 0) = planarSobolev m (v 0) (hv 0) (hvp 0))
    (hnonlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t) (wdot t) (g t) δ ν = 0)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hhigh : ∀ t ∈ Ico (0 : ℝ) 1, ‖planarSobolev (m + 2) (w t) (hw t) (hwp t)‖ ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(planarSobolev m (w t) (hw t) (hwp t) - planarSobolev m (v t) (hv t) (hvp t)).val‖ ≤
        δ * ScaledEstimates.errorConstant (4 * D + 1) ((residualConstant m ν M) ^ 2) := by
  let e : ℝ → Plane → Plane := fun t p => w t p - v t p
  have he : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (e t) := fun t => (hw t).sub (hv t)
  have hep : ∀ t p n, e t (p + shift 1 n) = e t p :=
    fun t p n => congrArg₂ (· - ·) (hwp t p n) (hvp t p n)
  have hed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (e t) p = 0 := by
    intro t ht p
    rw [show e t = fun q => w t q - v t q from rfl,
      PeriodicCoreField.divergence_sub (hw t) (hv t), hwd t ht, hvd t ht, sub_self]
  have hE : ∀ t, planarSobolev m (e t) (he t) (hep t) =
      planarSobolev m (w t) (hw t) (hwp t) - planarSobolev m (v t) (hv t) (hvp t) :=
    fun t => planarSobolev_sub m (w t) (v t) (hw t) (hv t) (hwp t) (hvp t)
  have hbound := linearized_norm_error_le m U e hU he hUp hep hUd hed
    (fun t => (wdot t - vdot t).val) (fun t => -(smallResidual m (w t) (hw t) (hwp t) δ ν).val)
    hD (residualConstant_nonneg m hν hM) hδ hbackground
    (fun t ht => difference_hasDerivAt m w v hw hv hwp hvp (hwt t ht) (hvt t ht))
    (by rw [hE 0, hstart, sub_self]; rfl)
    (fun t ht => congrArg (fun q : Sobolev (m : ℝ) => q.val)
      (error_equation m (U t) (w t) (v t) (hU t) (hw t) (hv t) (hUp t) (hwp t) (hvp t)
        (wdot t) (vdot t) (g t) δ ν (hnonlinear t ht) (hlinear t ht)))
    (fun t ht => by
      rw [norm_neg]
      exact (underlying_norm_le (Nat.cast_nonneg m) _).trans
        (norm_smallResidual_le m (w t) (hw t) (hwp t) hδ hν (hhigh t ht)))
  simpa only [hE] using hbound

/-- The actual physical estimate with solenoidality required only on the solution interval. -/
theorem hydrodynamic_sobolev_error_le (m : ℕ) (hm : 2 ≤ m) (U w v : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t) p = 0)
    (hwd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (w t) p = 0)
    (hvd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (v t) p = 0)
    (wdot vdot g : ℝ → Sobolev (m : ℝ)) {D M V δ ν : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hV : 0 ≤ V) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hwt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w r) (hw r) (hwp r)) (wdot t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : planarSobolev m (w 0) (hw 0) (hwp 0) = planarSobolev m (v 0) (hv 0) (hvp 0))
    (hnonlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w t) (hU t) (hw t) (hUp t) (hwp t) (wdot t) (g t) δ ν = 0)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hhigh_w : ∀ t ∈ Icc (0 : ℝ) 1, ‖planarSobolev (2 * m) (w t) (hw t) (hwp t)‖ ≤ M)
    (hhigh_v : ∀ t ∈ Icc (0 : ℝ) 1, ‖planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ V) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev m (w t) (hw t) (hwp t) - planarSobolev m (v t) (hv t) (hvp t)‖ ≤
        Real.sqrt δ * interpolationConstant m ν D M V := by
  have hlow := hydrodynamic_L2_error_le m U w v hU hw hv hUp hwp hvp hUd hwd hvd
    wdot vdot g hD hM hδ hν hbackground hwt hvt hstart hnonlinear hlinear
    (fun t ht => (norm_ofSmoothVector_mono (by omega : m + 2 ≤ 2 * m)
      (SobolevLens.ofPeriodicPlanar (w t) (hw t) (hwp t))).trans
      (hhigh_w t ⟨ht.1, ht.2.le⟩))
  intro t ht
  have hh : ‖planarSobolev (2 * m) (w t) (hw t) (hwp t) -
      planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ M + V :=
    (norm_sub_le _ _).trans (add_le_add (hhigh_w t ht) (hhigh_v t ht))
  have hb := norm_smooth_sub_le_of_bounds m
    (SobolevLens.ofPeriodicPlanar (w t) (hw t) (hwp t))
    (SobolevLens.ofPeriodicPlanar (v t) (hv t) (hvp t)) (hlow t ht) hh
  have hfactor : 0 ≤ ScaledEstimates.errorConstant (4 * D + 1)
      ((residualConstant m ν M) ^ 2) * (M + V) :=
    mul_nonneg (ScaledEstimates.errorConstant_nonneg _ _) (add_nonneg hM hV)
  simpa only [planarSobolev, mul_assoc, Real.sqrt_mul' δ hfactor,
    interpolationConstant] using hb

/-- The actual physical estimate with solenoidality required only on the solution interval. -/
theorem hydrodynamic_uniform_convergence (m : ℕ) (hm : 2 ≤ m)
    (U v : ℝ → Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ δ t p n, w δ t (p + shift 1 n) = w δ t p)
    (hvp : ∀ t p n, v t (p + shift 1 n) = v t p)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t) p = 0)
    (hwd : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (w δ t) p = 0)
    (hvd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (v t) p = 0)
    (wdot : ℝ → ℝ → Sobolev (m : ℝ)) (vdot g : ℝ → Sobolev (m : ℝ))
    {D M V ν : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hV : 0 ≤ V) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hwt : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w δ r) (hw δ r) (hwp δ r)) (wdot δ t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : ∀ δ > 0,
      planarSobolev m (w δ 0) (hw δ 0) (hwp δ 0) = planarSobolev m (v 0) (hv 0) (hvp 0))
    (hnonlinear : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t)
        (wdot δ t) (g t) δ ν = 0)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hhigh_w : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev (2 * m) (w δ t) (hw δ t) (hwp δ t)‖ ≤ M)
    (hhigh_v : ∀ t ∈ Icc (0 : ℝ) 1, ‖planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ V) :
    TendstoUniformlyOn (fun δ t => planarSobolev m (w δ t) (hw δ t) (hwp δ t))
      (fun t => planarSobolev m (v t) (hv t) (hvp t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt₀ : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
    simpa only [Real.sqrt_zero] using hsqrt₀.tendsto.mono_left nhdsWithin_le_nhds
  apply ScaledEstimates.tendstoUniformlyOn_of_norm_error_bound hsqrt
  filter_upwards [self_mem_nhdsWithin, hhigh_w] with δ hδ hh
  exact hydrodynamic_sobolev_error_le m hm U (w δ) v hU (hw δ) hv hUp (hwp δ) hvp
    hUd (hwd δ hδ) hvd (wdot δ) vdot g hD hM hV hδ.le hν hbackground
    (hwt δ hδ) hvt (hstart δ hδ) (hnonlinear δ hδ) hlinear hh hhigh_v

/-- The actual physical estimate with solenoidality required only on the solution interval. -/
theorem eventually_high_bound_of_forced_equations (n : ℕ) (hn : 4 ≤ n)
    (U : ℝ → Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hwp : ∀ δ t p k, w δ t (p + shift 1 k) = w δ t p)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t) p = 0)
    (hwd : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (w δ t) p = 0)
    (wdot : ℝ → ℝ → Sobolev (n : ℝ)) (f : ℝ → Sobolev (n : ℝ))
    {D F M₀ ν : ℝ} (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev (n + 3) (U t) (hU t) (hUp t)‖ ≤ D)
    (htime : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev n (w δ r) (hw δ r) (hwp δ r)) (wdot δ t) t)
    (hstart : ∀ δ > 0, ‖planarSobolev n (w δ 0) (hw δ 0) (hwp δ 0)‖ ≤ M₀)
    (heq : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      wdot δ t + projectedMixed n (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t) +
        δ • (ν • viscousSobolev n (w δ t) (hw δ t) (hwp δ t)) +
        δ • selfConvection n (w δ t) (hw δ t) (hwp δ t) = f t)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1, ‖f t‖ ≤ F) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev n (w δ t) (hw δ t) (hwp δ t)‖ ≤ uniformHighBound n D F M₀ := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ smallParameterThreshold n D F M₀ :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)).eventually
      (Iio_mem_nhds (smallParameterThreshold_pos n D F M₀))).mono (fun _ h => h.le)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδsmall
  exact physical_high_norm_le_of_forced_sobolev_equation n hn U (w δ) hU (hw δ)
    hUp (hwp δ) hUd (hwd δ hδ) (wdot δ) f hD hM₀ hδ.le hν hδsmall hbackground
    (htime δ hδ) (hstart δ hδ) (heq δ hδ) hforcing

/-- The actual physical estimate with solenoidality required only on the solution interval. -/
theorem hydrodynamic_uniform_convergence_of_equations (m : ℕ) (hm : 2 ≤ m)
    (U v : ℝ → Plane → Plane) (w : ℝ → ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ δ t, ContDiff ℝ (⊤ : ℕ∞) (w δ t))
    (hv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hUp : ∀ t p k, U t (p + shift 1 k) = U t p)
    (hwp : ∀ δ t p k, w δ t (p + shift 1 k) = w δ t p)
    (hvp : ∀ t p k, v t (p + shift 1 k) = v t p)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (U t) p = 0)
    (hwd : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (w δ t) p = 0)
    (hvd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, divergence (v t) p = 0)
    (wdot : ℝ → ℝ → Sobolev (m : ℝ)) (vdot g : ℝ → Sobolev (m : ℝ))
    (wdotHigh : ℝ → ℝ → Sobolev ((2 * m : ℕ) : ℝ))
    (gHigh : ℝ → Sobolev ((2 * m : ℕ) : ℝ))
    {D DHigh F M₀ V ν : ℝ}
    (hD : 0 ≤ D) (hDHigh : 0 ≤ DHigh) (hM₀ : 0 ≤ M₀) (hV : 0 ≤ V) (hν : 0 ≤ ν)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, derivativeBound (U t) ≤ D)
    (hbackgroundHigh : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖planarSobolev (2 * m + 3) (U t) (hU t) (hUp t)‖ ≤ DHigh)
    (hwt : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (w δ r) (hw δ r) (hwp δ r)) (wdot δ t) t)
    (hwtHigh : ∀ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev (2 * m) (w δ r) (hw δ r) (hwp δ r))
        (wdotHigh δ t) t)
    (hvt : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => planarSobolev m (v r) (hv r) (hvp r)) (vdot t) t)
    (hstart : ∀ δ > 0,
      planarSobolev m (w δ 0) (hw δ 0) (hwp δ 0) =
        planarSobolev m (v 0) (hv 0) (hvp 0))
    (hstartHigh : ∀ δ > 0,
      ‖planarSobolev (2 * m) (w δ 0) (hw δ 0) (hwp δ 0)‖ ≤ M₀)
    (hnonlinear : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      perturbationResidual m (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t)
        (wdot δ t) (g t) δ ν = 0)
    (hnonlinearHigh : ∀ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1,
      wdotHigh δ t +
        projectedMixed (2 * m) (U t) (w δ t) (hU t) (hw δ t) (hUp t) (hwp δ t) +
        δ • (ν • viscousSobolev (2 * m) (w δ t) (hw δ t) (hwp δ t)) +
        δ • selfConvection (2 * m) (w δ t) (hw δ t) (hwp δ t) = gHigh t)
    (hlinear : ∀ t ∈ Ico (0 : ℝ) 1,
      vdot t + projectedMixed m (U t) (v t) (hU t) (hv t) (hUp t) (hvp t) = g t)
    (hforcingHigh : ∀ t ∈ Ico (0 : ℝ) 1, ‖gHigh t‖ ≤ F)
    (hhigh_v : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev (2 * m) (v t) (hv t) (hvp t)‖ ≤ V) :
    TendstoUniformlyOn (fun δ t => planarSobolev m (w δ t) (hw δ t) (hwp δ t))
      (fun t => planarSobolev m (v t) (hv t) (hvp t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
  have hhigh_w := eventually_high_bound_of_forced_equations (2 * m) (by omega)
    U w hU hw hUp hwp hUd hwd wdotHigh gHigh hDHigh hM₀ hν hbackgroundHigh
    hwtHigh hstartHigh hnonlinearHigh hforcingHigh
  exact IntervalHydrodynamicLimit.hydrodynamic_uniform_convergence m hm U v w hU hw hv
    hUp hwp hvp hUd hwd hvd wdot vdot g hD
    (uniformHighBound_nonneg (2 * m) DHigh F M₀) hV hν hbackground hwt hvt
    hstart hnonlinear hlinear hhigh_w hhigh_v

end FlowAnalysis.IntervalHydrodynamicLimit
