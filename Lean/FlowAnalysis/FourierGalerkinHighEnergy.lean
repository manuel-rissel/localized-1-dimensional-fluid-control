module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinDerivatives
public import FlowAnalysis.ContinuousCoefficientEnergyBounds
public import FlowAnalysis.FourierGalerkinSobolevBase

@[expose] public section

/-!
# Uniform higher Sobolev budgets for the actual Galerkin equation

The finite projection commutes with physical derivatives. The resulting exact
energy derivative therefore satisfies the two-dimensional nonlinear estimates
with constants independent of the cutoff. An integral Hm budget gives a uniform
Hm bound and an integral H(m+1) budget, retaining the zero Fourier mode.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinHighEnergy

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinProjection FourierGalerkinEvolution
open FourierGalerkinDerivatives PhysicalHighBootstrap
open FourierSobolevEnergy PeriodicSobolev BoundedDerivative HigherEnergyEvolution
open CoreTransportSobolev SobolevLens StokesDerivativeEnergy DerivativeEnergyCancellation
open PhysicalTranslatedControl SmoothSobolev SobolevDerivativeBounds
open DissipationSobolevBridge ViscousProfiles

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 10000

attribute [local instance] FourierGalerkinSobolevBase.fastModule
  FourierGalerkinSobolevBase.fastNormed FourierGalerkinSobolevBase.fastMulAction
  FourierGalerkinSobolevBase.fastDistribMulAction

local instance fastSMul (S : Finset Frequency) : SMul ℝ (Space S) :=
  (FourierGalerkinSobolevBase.fastModule S).toSMul

local instance fastBoundedSMul (S : Finset Frequency) : IsBoundedSMul ℝ (Space S) :=
  @NormedSpace.toIsBoundedSMul ℝ (Space S) _ _ (FourierGalerkinSobolevBase.fastNormed S)
local instance fastContinuousSMul (S : Finset Frequency) : ContinuousSMul ℝ (Space S) :=
  IsBoundedSMul.continuousSMul

theorem energy_eq (S : Finset Frequency) (m : ℕ) (u : Space S) :
    energy m (field S u) = ∑ a : MultiIndex m, ‖multiDerivative m a (realizeMap S m u)‖ ^ 2 := by
  unfold energy derivativeEnergy
  apply Finset.sum_congr rfl
  intro a _
  rw [realizeMap_apply, realize_apply, multiDerivative_planarSobolev]

theorem dissipation_eq (S : Finset Frequency) (m : ℕ) (u : Space S) :
    dissipation m (field S u) = ∑ a : MultiIndex m,
      (inner ℂ (multiDerivative m a (realizeMap S m (stokesVector S u)))
        (multiDerivative m a (realizeMap S m u))).re := by
  rw [dissipation, ← derivativeViscousPairing_eq_dissipation]
  unfold derivativeViscousPairing
  apply Finset.sum_congr rfl
  intro a _
  rw [realizeMap_apply, realizeMap_apply, field_stokesVector]
  simp only [realize_apply, multiDerivative_planarSobolev]
  change (inner ℂ _ _).re = (inner ℂ
    (derivativeField m (ofPeriodicPlanar (ViscousProfiles.negativeLaplacian (field S u))
      (ViscousProfiles.negativeLaplacian_contDiff (smooth _))
      (ViscousProfiles.negativeLaplacian_periodic (periodic _))) a) _).re
  rw [ofPeriodicPlanar_negativeLaplacian]

theorem energy_continuous (S : Finset Frequency) (m : ℕ) :
    Continuous (fun u : Space S => energy m (field S u)) := by
  simp_rw [energy_eq]
  exact continuous_finsetSum _ (fun a _ =>
    (((multiDerivative m a).continuous.comp (realizeMap S m).continuous).norm.pow 2))

theorem dissipation_continuous (S : Finset Frequency) (m : ℕ) :
    Continuous (fun u : Space S => dissipation m (field S u)) := by
  simp_rw [dissipation_eq]
  apply continuous_finsetSum
  intro a _
  exact Complex.continuous_re.comp
    ((((multiDerivative m a).continuous.comp (realizeMap S m).continuous).comp
      (stokesVector S).continuous).inner
      ((multiDerivative m a).continuous.comp (realizeMap S m).continuous))

def rateConstant (m : ℕ) (ν : ℝ) : ℝ :=
  if m = 2 then ν + energyScale 2 else highCoefficient m + energyScale m

def integralConstant (m : ℕ) (ν : ℝ) : ℝ :=
  if m = 2 then h2Coefficient ν else highCoefficient m

theorem rateConstant_nonneg (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    0 ≤ rateConstant m ν := by
  unfold rateConstant
  split
  · exact add_nonneg hν.le (energyScale_nonneg 2)
  · exact add_nonneg (highCoefficient_nonneg m) (energyScale_nonneg m)

theorem integralConstant_nonneg (m : ℕ) {ν : ℝ} (hν : 0 < ν) :
    0 ≤ integralConstant m ν := by
  unfold integralConstant
  split
  · exact h2Coefficient_nonneg hν
  · exact highCoefficient_nonneg m

theorem rate_bound (m : ℕ) (hm : 2 ≤ m) {ν : ℝ} (hν : 0 < ν)
    (u f : SmoothField) (hu : ∀ p, PhysicalStress.divergence (u : ℝ × ℝ → ℝ × ℝ) p = 0) :
    energyRate m ν u f + ν * dissipation m u ≤
      (rateConstant m ν + integralConstant m ν * ‖realize m u‖ ^ 2) * energy m u +
        (derivativeEnergyConstant m) ^ 2 * ‖realize m f‖ ^ 2 := by
  by_cases h : m = 2
  · subst m
    simpa only [rateConstant, integralConstant, ↓reduceIte] using h2_energyRate_bound hν u f hu
  · have h' := high_energyRate_bound m (by omega) hν.le u f hu
    simp only [rateConstant, integralConstant, ite_eq_right h]
    convert h' using 1
    ring

def forceBudget (m : ℕ) (M : ℝ) : ℝ := (derivativeEnergyConstant m) ^ 2 * M ^ 2

def energyBudget (m : ℕ) (ν a b E₀ M J : ℝ) : ℝ :=
  ContinuousCoefficientEnergyBounds.bound a b (rateConstant m ν) (integralConstant m ν)
    (forceBudget m M) E₀ J

def dissipationBudget (m : ℕ) (ν a b E₀ M J : ℝ) : ℝ :=
  ContinuousCoefficientEnergyBounds.dissipationBudget a b (rateConstant m ν)
    (integralConstant m ν) (forceBudget m M) E₀ J ν

def nextBudget (m : ℕ) (ν a b E₀ M J : ℝ) : ℝ :=
  coercivityConstant m * ((b - a) * energyBudget m ν a b E₀ M J +
    dissipationBudget m ν a b E₀ M J)

theorem energyBudget_nonneg (m : ℕ) (ν a b E₀ M J : ℝ) (hE₀ : 0 ≤ E₀) :
    0 ≤ energyBudget m ν a b E₀ M J :=
  ContinuousCoefficientEnergyBounds.bound_nonneg hE₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem nextBudget_nonneg (m : ℕ) {ν a b E₀ M J : ℝ} (hν : 0 < ν)
    (hab : a ≤ b) (hE₀ : 0 ≤ E₀) (hJ : 0 ≤ J) :
    0 ≤ nextBudget m ν a b E₀ M J := by
  apply mul_nonneg (coercivityConstant_pos m).le
  apply add_nonneg
  · exact mul_nonneg (sub_nonneg.mpr hab) (energyBudget_nonneg m _ _ _ _ _ _ hE₀)
  · exact ContinuousCoefficientEnergyBounds.dissipationBudget_nonneg hab
      (rateConstant_nonneg m hν) (integralConstant_nonneg m hν)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hE₀ hJ hν

/-- Only the instantaneous force value enters the actual finite RHS. -/
theorem physicalRhs_force_congr (S : Finset Frequency) (ν : ℝ)
    (f g : ℝ → TorusL2) (t : ℝ) (u : Space S) (h : f t = g t) :
    physicalRhs S ν f t u = physicalRhs S ν g t u := by
  unfold physicalRhs
  rw [h]

/-- Isolate the forcing-evaluation conversion before differentiating energy. -/
theorem actual_energy_hasDerivAt (S : Finset Frequency) (m : ℕ) (ν : ℝ)
    (f : ℝ → SmoothField) {u : ℝ → Space S} {t : ℝ}
    (hu : HasDerivAt u
      (physicalRhs S ν (fun s => (realize 0 (f s)).val) t (u t)) t) :
    HasDerivAt (fun s => energy m (field S (u s)))
      (energyRate m ν (field S (u t)) (f t)) t := by
  have he := physicalRhs_force_congr S ν (fun s => (realize 0 (f s)).val)
    (fun _ => (realize 0 (f t)).val) t (u t) rfl
  exact FourierGalerkinDerivatives.energy_hasDerivAt S m ν (f t) (hu.congr_deriv he)

/-- The actual Galerkin ODE yields the scalar energy inequality at every
integer order at least two. -/
theorem energy_derivative_bound (S : Finset Frequency) (m : ℕ) (hm : 2 ≤ m)
    {ν a b : ℝ} (hν : 0 < ν) (f : ℝ → SmoothField) {u : ℝ → Space S}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u
      (physicalRhs S ν (fun t => (realize 0 (f t)).val) t (u t)) (Icc a b) t)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖realize m (f t)‖ ≤ M) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => energy m (field S (u s)))
        (energyRate m ν (field S (u t)) (f t)) t ∧
      energyRate m ν (field S (u t)) (f t) + ν * dissipation m (field S (u t)) ≤
        (rateConstant m ν + integralConstant m ν * ‖realize m (field S (u t))‖ ^ 2) *
          energy m (field S (u t)) + forceBudget m M := by
  intro t ht
  refine ⟨actual_energy_hasDerivAt S m ν f
    ((hu t (mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)), ?_⟩
  have h := rate_bound m hm hν (field S (u t)) (f t) (field_divergence S (u t))
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hM t (mem_Icc_of_Ioo ht)) 2)
    (sq_nonneg _)) _)

/-- A time-integrated Hm estimate advances to a uniform derivative-energy
bound and a time-integrated H(m+1) estimate, for actual coefficient solutions. -/
theorem budgets_of_integral (S : Finset Frequency) (m : ℕ) (hm : 2 ≤ m)
    {ν a b : ℝ} (hν : 0 < ν) (hab : a ≤ b) (f : ℝ → SmoothField)
    {u : ℝ → Space S}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u
      (physicalRhs S ν (fun t => (realize 0 (f t)).val) t (u t)) (Icc a b) t)
    (E₀ M J : ℝ) (hE₀ : 0 ≤ E₀)
    (hstart : energy m (field S (u a)) ≤ E₀)
    (hM : ∀ t ∈ Icc a b, ‖realize m (f t)‖ ≤ M)
    (hJ : (∫ t in a..b, ‖realize m (field S (u t))‖ ^ 2) ≤ J) :
    (∀ t ∈ Icc a b, energy m (field S (u t)) ≤ energyBudget m ν a b E₀ M J) ∧
    (∫ t in a..b, ‖realize (m + 1) (field S (u t))‖ ^ 2) ≤ nextBudget m ν a b E₀ M J := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hEc := (energy_continuous S m).comp_continuousOn hc
  have hDc := (dissipation_continuous S m).comp_continuousOn hc
  have hqc := ((realizeMap S m).continuous.comp_continuousOn hc).norm.pow 2
  have hd := energy_derivative_bound S m hm hν f hu M hM
  have hE := ContinuousCoefficientEnergyBounds.energy_le hab
    (rateConstant_nonneg m hν) (integralConstant_nonneg m hν)
    (show 0 ≤ forceBudget m M from mul_nonneg (sq_nonneg _) (sq_nonneg _)) hE₀ hν.le
    hEc hqc (fun t _ => energy_nonneg m _) (fun t _ => dissipation_nonneg m _)
    (fun t _ => sq_nonneg _) (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2) hstart hJ
  have hD := ContinuousCoefficientEnergyBounds.dissipation_integral_le hab
    (rateConstant_nonneg m hν) (integralConstant_nonneg m hν)
    (show 0 ≤ forceBudget m M from mul_nonneg (sq_nonneg _) (sq_nonneg _)) hE₀ hν
    hEc hDc hqc (fun t _ => energy_nonneg m _) (fun t _ => dissipation_nonneg m _)
    (fun t _ => sq_nonneg _) (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2) hstart hJ
  refine ⟨hE, ?_⟩
  have hEi := hEc.intervalIntegrable_of_Icc (μ := volume) hab
  have hDi := hDc.intervalIntegrable_of_Icc (μ := volume) hab
  have hnextc := ((realizeMap S (m + 1)).continuous.comp_continuousOn hc).norm.pow 2
  have hEI : (∫ t in a..b, energy m (field S (u t))) ≤
      (b - a) * energyBudget m ν a b E₀ M J := by
    calc
      _ ≤ ∫ _ in a..b, energyBudget m ν a b E₀ M J :=
        intervalIntegral.integral_mono_on hab hEi intervalIntegrable_const hE
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hpoint := intervalIntegral.integral_mono_on hab
    (hnextc.intervalIntegrable_of_Icc (μ := volume) hab)
    ((hEi.add hDi).const_mul (coercivityConstant m))
    (fun t _ => PhysicalHighBootstrap.next_norm_sq_le m (field S (u t)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hEi hDi] at hpoint
  exact hpoint.trans (mul_le_mul_of_nonneg_left (add_le_add hEI hD) (coercivityConstant_pos m).le)

end FlowAnalysis.FourierGalerkinHighEnergy
