module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalHighEnergy
public import FlowAnalysis.PhysicalEnergyEvolution
public import FlowAnalysis.StokesDerivativeEnergy
public import FlowAnalysis.FixedBackgroundEnergy

@[expose] public section

/-!
# Actual higher derivative energy evolution

The finite coordinate-derivative energy is differentiated using genuine
L2-valued HasDerivAt hypotheses. Its forcing and nonlinear pairings are
estimated from the actual differentiated physical equation. The final
small-parameter comparison supplies a uniform high Sobolev bound without
assuming either an energy inequality or an a priori bound on the unknown.

Existence of the smooth trajectory and its stated time regularity remain
explicit inputs; the module does not claim a PDE existence theorem.
-/

noncomputable section

namespace FlowAnalysis.HigherEnergyEvolution

open Set
open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens PeriodicSobolev
open FourierSobolevEnergy CoreTransportSobolev Periodization PhysicalStress
open PhysicalHighEnergy PhysicalEnergyEvolution SobolevDerivativeBounds
open StokesDerivativeEnergy TorusLaplacian ViscousProfiles
open FixedBackgroundEnergy

abbrev Plane := ℝ × ℝ

/-- A real pairing of the actual finite derivative families. -/
def derivativePairing (m : ℕ) (f g : SmoothVector) : ℝ :=
  ∑ a : MultiIndex m, (inner ℂ (derivativeField m f a) (derivativeField m g a)).re

theorem derivativePairing_bound (m : ℕ) (f g : SmoothVector) :
    |derivativePairing m f g| ≤
      derivativeEnergyConstant m * ‖ofSmoothVector m f‖ * ‖ofSmoothVector m g‖ := by
  unfold derivativePairing
  calc
    _ ≤ ∑ a : MultiIndex m,
        |(inner ℂ (derivativeField m f a) (derivativeField m g a)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : MultiIndex m,
        ((2 * Real.pi) ^ m * ‖ofSmoothVector m f‖) *
          ((2 * Real.pi) ^ m * ‖ofSmoothVector m g‖) := by
      apply Finset.sum_le_sum
      intro a _
      apply (PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans
      exact mul_le_mul (derivativeField_norm_le m f a) (derivativeField_norm_le m g a)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, derivativeEnergyConstant]
      rw [Nat.mul_comm 2 m, pow_mul]
      ring

/-- Differentiability is asserted for each actual derivative field, not
for the raw norm, which need not be differentiable at zero. -/
theorem derivativeEnergy_hasDerivAt (m : ℕ) (w : ℝ → SmoothVector)
    (wdot : MultiIndex m → TorusL2) (r : ℝ)
    (htime : ∀ a, HasDerivAt (fun t => derivativeField m (w t) a) (wdot a) r) :
    HasDerivAt (fun t => derivativeEnergy m (derivativeField m (w t)))
      (2 * ∑ a : MultiIndex m, (inner ℂ (wdot a) (derivativeField m (w r) a)).re) r := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => norm_sq_hasDerivAt (htime a))
  simpa only [derivativeEnergy, Finset.mul_sum] using h

def energyScale (m : ℕ) : ℝ := 3 ^ (m + 1)

theorem energyScale_nonneg (m : ℕ) : 0 ≤ energyScale m := by
  unfold energyScale
  positivity

/-- This fixed multiple of the genuine finite derivative energy dominates
the Fourier-defined Hm norm squared by the proved norm-equivalence theorem. -/
def energyEnvelope (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hp : ∀ p n, w (p + shift 1 n) = w p) : ℝ :=
  energyScale m * derivativeEnergy m (derivativeField m (ofPeriodicPlanar w hw hp))

theorem energyEnvelope_nonneg (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hp : ∀ p n, w (p + shift 1 n) = w p) :
    0 ≤ energyEnvelope m w hw hp :=
  mul_nonneg (energyScale_nonneg m) (derivativeEnergy_nonneg m _)

theorem energyEnvelope_controls_norm (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hp : ∀ p n, w (p + shift 1 n) = w p) :
    ‖planarSobolev m w hw hp‖ ^ 2 ≤ energyEnvelope m w hw hp :=
  norm_sq_le_derivative_energy m (ofPeriodicPlanar w hw hp)

theorem energyEnvelope_le_norm_sq (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hp : ∀ p n, w (p + shift 1 n) = w p) :
    energyEnvelope m w hw hp ≤
      energyScale m * derivativeEnergyConstant m * ‖planarSobolev m w hw hp‖ ^ 2 := by
  change energyScale m * derivativeEnergy m (derivativeField m (ofPeriodicPlanar w hw hp)) ≤ _
  have h := mul_le_mul_of_nonneg_left
    (derivative_energy_le_norm_sq m (ofPeriodicPlanar w hw hp)) (energyScale_nonneg m)
  convert h using 1
  unfold planarSobolev
  ring

theorem energyEnvelope_hasDerivAt (m : ℕ) (w : ℝ → Plane → Plane)
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (wdot : MultiIndex m → TorusL2) (r : ℝ)
    (htime : ∀ a, HasDerivAt
      (fun t => derivativeField m (ofPeriodicPlanar (w t) (hw t) (hp t)) a) (wdot a) r) :
    HasDerivAt (fun t => energyEnvelope m (w t) (hw t) (hp t))
      (2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (wdot a) (derivativeField m (ofPeriodicPlanar (w r) (hw r) (hp r)) a)).re) r := by
  convert (derivativeEnergy_hasDerivAt m
    (fun t => ofPeriodicPlanar (w t) (hw t) (hp t)) wdot r htime).const_mul (energyScale m)
    using 1
  · rfl
  · ring

/-- Summing the actual differentiated equation yields its exact energy
balance before any term is estimated or discarded. -/
theorem finite_pairing_balance {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x xdot q a b g : ι → X) (δ ν : ℝ)
    (heq : ∀ i, xdot i + q i + δ • (ν • a i) + δ • b i = g i) :
    (∑ i, (inner ℂ (xdot i) (x i)).re) +
      (∑ i, (inner ℂ (q i) (x i)).re) +
      δ * (ν * ∑ i, (inner ℂ (a i) (x i)).re) +
      δ * (∑ i, (inner ℂ (b i) (x i)).re) =
        ∑ i, (inner ℂ (g i) (x i)).re := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => congrArg (fun z : X => (inner ℂ z (x i)).re) (heq i))
  simpa only [inner_add_left, Complex.add_re, complex_real_inner_smul_left,
    Finset.sum_add_distrib, Finset.mul_sum] using h

theorem finite_energy_pairing_bound {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x xdot q a b g : ι → X) {δ ν Q B F : ℝ}
    (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (heq : ∀ i, xdot i + q i + δ • (ν • a i) + δ • b i = g i)
    (hq : |∑ i, (inner ℂ (q i) (x i)).re| ≤ Q)
    (ha : 0 ≤ ∑ i, (inner ℂ (a i) (x i)).re)
    (hb : |∑ i, (inner ℂ (b i) (x i)).re| ≤ B)
    (hg : |∑ i, (inner ℂ (g i) (x i)).re| ≤ F) :
    2 * ∑ i, (inner ℂ (xdot i) (x i)).re ≤ 2 * Q + 2 * δ * B + 2 * F := by
  have he := finite_pairing_balance x xdot q a b g δ ν heq
  have hqn := (abs_le.mp hq).1
  have hbn := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hδ
  have hgu := (abs_le.mp hg).2
  have hv : 0 ≤ δ * (ν * ∑ i, (inner ℂ (a i) (x i)).re) := by positivity
  linarith

def differentiatedMixed (m : ℕ) (U w : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (a : MultiIndex m) : TorusL2 :=
  leray (derivativeField m (ofPeriodicPlanar (physicalMixed U w)
    (physicalMixed_contDiff hU hw) (physicalMixed_periodic hUp hwp)) a)

def differentiatedSelf (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (a : MultiIndex m) : TorusL2 :=
  leray (derivativeField m (ofPeriodicPlanar (transport w w)
    (transport_contDiff hw hw) (transport_periodic hwp hwp)) a)

def differentiatedViscous (m : ℕ) (w : Plane → Plane)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwp : ∀ p n, w (p + shift 1 n) = w p) (a : MultiIndex m) : TorusL2 :=
  derivativeField m (ofPeriodicPlanar (negativeLaplacian w)
    (negativeLaplacian_contDiff hw) (negativeLaplacian_periodic hwp)) a

/-- The differentiated rescaled perturbation equation. Every spatial term
is the actual derivative of the corresponding physical field, followed by
the actual Leray map where required. This is an equation hypothesis, not
an energy inequality or a bound on its solution. -/
def DifferentiatedEquation (m : ℕ) (U w g : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hgp : ∀ p n, g (p + shift 1 n) = g p)
    (wdot : MultiIndex m → TorusL2) (δ ν : ℝ) : Prop :=
  ∀ a, wdot a + differentiatedMixed m U w hU hw hUp hwp a +
    δ • (ν • differentiatedViscous m w hw hwp a) +
    δ • differentiatedSelf m w hw hwp a = derivativeField m (ofPeriodicPlanar g hg hgp) a

def backgroundCoefficient (m : ℕ) (D : ℝ) : ℝ :=
  energyScale m * (Fintype.card (MultiIndex m) : ℝ) * backgroundEnergyConstant m * D

def cubicCoefficient (m : ℕ) : ℝ := energyScale m * highEnergyConstant m

def forcingCoefficient (m : ℕ) (F : ℝ) : ℝ :=
  energyScale m * derivativeEnergyConstant m * F

theorem backgroundCoefficient_nonneg (m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ backgroundCoefficient m D := by
  unfold backgroundCoefficient
  exact mul_nonneg (mul_nonneg (mul_nonneg (energyScale_nonneg m) (Nat.cast_nonneg _))
    (backgroundEnergyConstant_nonneg m)) hD

theorem cubicCoefficient_nonneg (m : ℕ) : 0 ≤ cubicCoefficient m :=
  mul_nonneg (energyScale_nonneg m) (highEnergyConstant_nonneg m)

theorem forcingCoefficient_nonneg (m : ℕ) {F : ℝ} (hF : 0 ≤ F) :
    0 ≤ forcingCoefficient m F :=
  mul_nonneg (mul_nonneg (energyScale_nonneg m) (derivativeEnergyConstant_nonneg m)) hF

/-- The actual PDE yields its high energy pairing bound. All nonlinear,
viscous, and forcing estimates in this conclusion have been proved. -/
theorem physical_high_pairing_bound (m : ℕ) (hm : 4 ≤ m) (U w g : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hgp : ∀ p n, g (p + shift 1 n) = g p)
    (hUd : ∀ p, divergence U p = 0) (hwd : ∀ p, divergence w p = 0)
    (wdot : MultiIndex m → TorusL2) {δ ν : ℝ} (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (heq : DifferentiatedEquation m U w g hU hw hg hUp hwp hgp wdot δ ν) :
    2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (wdot a) (derivativeField m (ofPeriodicPlanar w hw hwp) a)).re ≤
      2 * backgroundCoefficient m ‖planarSobolev (m + 3) U hU hUp‖ *
          ‖planarSobolev m w hw hwp‖ ^ 2 +
        2 * δ * cubicCoefficient m * ‖planarSobolev m w hw hwp‖ ^ 3 +
        2 * ‖planarSobolev m w hw hwp‖ * forcingCoefficient m ‖planarSobolev m g hg hgp‖ := by
  have h := finite_energy_pairing_bound
    (derivativeField m (ofPeriodicPlanar w hw hwp)) wdot
    (differentiatedMixed m U w hU hw hUp hwp)
    (differentiatedViscous m w hw hwp) (differentiatedSelf m w hw hwp)
    (derivativeField m (ofPeriodicPlanar g hg hgp)) hδ hν heq
    (fixed_background_derivative_energy_bound m U w hU hw hUp hwp hUd hwd)
    (physical_derivativeField_viscous_pairing_nonneg m w hw hwp)
    (selfConvectionDerivativePairing_bound m hm w hw hwp hwd)
    (derivativePairing_bound m (ofPeriodicPlanar g hg hgp) (ofPeriodicPlanar w hw hwp))
  have hs := mul_le_mul_of_nonneg_left h (energyScale_nonneg m)
  convert hs using 1
  · ring
  · unfold backgroundCoefficient cubicCoefficient forcingCoefficient planarSobolev
    ring

def linearCoefficient (m : ℕ) (D : ℝ) : ℝ :=
  2 * backgroundCoefficient m D + cubicCoefficient m + 1

theorem linearCoefficient_nonneg (m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ linearCoefficient m D := by
  unfold linearCoefficient
  have hA := backgroundCoefficient_nonneg m hD
  have hC := cubicCoefficient_nonneg m
  positivity

/-- The Riccati inequality is obtained from the actual differentiated PDE,
the proved commutator estimates, and elementary cubic/Young algebra. -/
theorem physical_high_riccati_bound (m : ℕ) (hm : 4 ≤ m) (U w g : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hwp : ∀ p n, w (p + shift 1 n) = w p)
    (hgp : ∀ p n, g (p + shift 1 n) = g p)
    (hUd : ∀ p, divergence U p = 0) (hwd : ∀ p, divergence w p = 0)
    (wdot : MultiIndex m → TorusL2) {δ ν D F : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hν : 0 ≤ ν) (hD : 0 ≤ D)
    (hbackground : ‖planarSobolev (m + 3) U hU hUp‖ ≤ D)
    (hforcing : ‖planarSobolev m g hg hgp‖ ≤ F)
    (heq : DifferentiatedEquation m U w g hU hw hg hUp hwp hgp wdot δ ν) :
    2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (wdot a) (derivativeField m (ofPeriodicPlanar w hw hwp) a)).re ≤
      linearCoefficient m D * energyEnvelope m w hw hwp +
        δ * cubicCoefficient m * (energyEnvelope m w hw hwp) ^ 2 +
        (forcingCoefficient m F) ^ 2 := by
  have hp := physical_high_pairing_bound m hm U w g hU hw hg hUp hwp hgp hUd hwd
    wdot hδ.1 hν heq
  have hcontrols := energyEnvelope_controls_norm m w hw hwp
  have hA := backgroundCoefficient_nonneg m hD
  have hAm : backgroundCoefficient m ‖planarSobolev (m + 3) U hU hUp‖ ≤
      backgroundCoefficient m D := by
    unfold backgroundCoefficient
    exact mul_le_mul_of_nonneg_left hbackground
      (mul_nonneg (mul_nonneg (energyScale_nonneg m) (Nat.cast_nonneg _))
        (backgroundEnergyConstant_nonneg m))
  have hFm : forcingCoefficient m ‖planarSobolev m g hg hgp‖ ≤
      forcingCoefficient m F := by
    unfold forcingCoefficient
    exact mul_le_mul_of_nonneg_left hforcing
      (mul_nonneg (energyScale_nonneg m) (derivativeEnergyConstant_nonneg m))
  have hpairing : 2 * energyScale m * ∑ a : MultiIndex m,
        (inner ℂ (wdot a) (derivativeField m (ofPeriodicPlanar w hw hwp) a)).re ≤
      2 * backgroundCoefficient m D * energyEnvelope m w hw hwp +
        2 * δ * cubicCoefficient m * ‖planarSobolev m w hw hwp‖ ^ 3 +
        2 * ‖planarSobolev m w hw hwp‖ * forcingCoefficient m F := by
    apply hp.trans
    gcongr
  exact ScaledEstimates.cubic_pairing_to_riccati (planarSobolev m w hw hwp)
    (cubicCoefficient_nonneg m) hδ hcontrols hpairing

def initialEnergyBound (m : ℕ) (M₀ : ℝ) : ℝ :=
  energyScale m * derivativeEnergyConstant m * M₀ ^ 2

theorem initialEnergyBound_nonneg (m : ℕ) (M₀ : ℝ) : 0 ≤ initialEnergyBound m M₀ :=
  mul_nonneg (mul_nonneg (energyScale_nonneg m) (derivativeEnergyConstant_nonneg m))
    (sq_nonneg M₀)

def smallParameterThreshold (m : ℕ) (D F M₀ : ℝ) : ℝ :=
  ScaledEstimates.parameterThreshold (initialEnergyBound m M₀) (linearCoefficient m D)
    (cubicCoefficient m) (forcingCoefficient m F ^ 2)

def uniformHighBound (m : ℕ) (D F M₀ : ℝ) : ℝ :=
  Real.sqrt (ScaledEstimates.highBound (initialEnergyBound m M₀) (linearCoefficient m D)
    (forcingCoefficient m F ^ 2))

theorem smallParameterThreshold_pos (m : ℕ) (D F M₀ : ℝ) :
    0 < smallParameterThreshold m D F M₀ :=
  ScaledEstimates.parameterThreshold_pos (initialEnergyBound_nonneg m M₀)
    (cubicCoefficient_nonneg m) (sq_nonneg _) (linearCoefficient m D)

theorem smallParameterThreshold_le_one (m : ℕ) {D : ℝ} (hD : 0 ≤ D) (F M₀ : ℝ) :
    smallParameterThreshold m D F M₀ ≤ 1 :=
  ScaledEstimates.parameterThreshold_le_one (initialEnergyBound_nonneg m M₀)
    (linearCoefficient_nonneg m hD) (cubicCoefficient_nonneg m) (sq_nonneg _)

theorem uniformHighBound_nonneg (m : ℕ) (D F M₀ : ℝ) :
    0 ≤ uniformHighBound m D F M₀ := Real.sqrt_nonneg _

/-- Parameter-independent high Sobolev control for an actual smooth
rescaled perturbation trajectory on the entire fixed interval. The only
solution assumptions are its genuine time derivatives and differentiated
physical equation. The background, forcing, and initial data are bounded;
there is no supplied high-norm bound or energy inequality for w. -/
theorem physical_high_norm_le_of_equation (m : ℕ) (hm : 4 ≤ m)
    (U w g : ℝ → Plane → Plane)
    (hU : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (U t))
    (hw : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t))
    (hg : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (g t))
    (hUp : ∀ t p n, U t (p + shift 1 n) = U t p)
    (hwp : ∀ t p n, w t (p + shift 1 n) = w t p)
    (hgp : ∀ t p n, g t (p + shift 1 n) = g t p)
    (hUd : ∀ t p, divergence (U t) p = 0)
    (hwd : ∀ t p, divergence (w t) p = 0)
    (wdot : ℝ → MultiIndex m → TorusL2) {D F M₀ δ ν : ℝ}
    (hD : 0 ≤ D) (hM₀ : 0 ≤ M₀) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hsmall : δ ≤ smallParameterThreshold m D F M₀)
    (hbackground : ∀ t ∈ Ico (0 : ℝ) 1, ‖planarSobolev (m + 3) (U t) (hU t) (hUp t)‖ ≤ D)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : MultiIndex m,
      HasDerivAt (fun r => derivativeField m (ofPeriodicPlanar (w r) (hw r) (hwp r)) a)
        (wdot t a) t)
    (hstart : ‖planarSobolev m (w 0) (hw 0) (hwp 0)‖ ≤ M₀)
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      DifferentiatedEquation m (U t) (w t) (g t) (hU t) (hw t) (hg t)
        (hUp t) (hwp t) (hgp t) (wdot t) δ ν)
    (hforcing : ∀ t ∈ Ico (0 : ℝ) 1, ‖planarSobolev m (g t) (hg t) (hgp t)‖ ≤ F) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planarSobolev m (w t) (hw t) (hwp t)‖ ≤ uniformHighBound m D F M₀ := by
  let z : ℝ → Sobolev (m : ℝ) := fun t => planarSobolev m (w t) (hw t) (hwp t)
  let y : ℝ → ℝ := fun t => energyEnvelope m (w t) (hw t) (hwp t)
  let d : ℝ → ℝ := fun t => 2 * energyScale m * ∑ a : MultiIndex m,
    (inner ℂ (wdot t a) (derivativeField m (ofPeriodicPlanar (w t) (hw t) (hwp t)) a)).re
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (d t) t :=
    fun t ht => energyEnvelope_hasDerivAt m w hw hwp (wdot t) t (htime t ht)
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
    exact physical_high_riccati_bound m hm (U t) (w t) (g t) (hU t) (hw t) (hg t)
      (hUp t) (hwp t) (hgp t) (hUd t) (hwd t) (wdot t) hδunit hν hD
      (hbackground t ht) (hforcing t ht) (heq t ht)
  exact ScaledEstimates.norm_le_of_high_energy (u := z) hy hslope
    (initialEnergyBound_nonneg m M₀) (linearCoefficient_nonneg m hD)
    (cubicCoefficient_nonneg m) (sq_nonneg _) hδ hstartE hsmall henergy
    (fun t _ => energyEnvelope_controls_norm m (w t) (hw t) (hwp t))

end FlowAnalysis.HigherEnergyEvolution
