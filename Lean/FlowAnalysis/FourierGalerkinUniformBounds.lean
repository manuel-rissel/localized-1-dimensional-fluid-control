module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinHighEnergy

@[expose] public section

/-!
# Cutoff-independent all-order bounds for actual Galerkin solutions

The two-dimensional enstrophy estimate seeds a genuine induction: the time
integral at one order controls the nonlinear coefficient at that same order,
and viscous dissipation then supplies the next time integral. The inputs are
bounds on initial data and prescribed forcing, not bounds on the solutions.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinUniformBounds

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinProjection FourierGalerkinEvolution
open FourierGalerkinHighEnergy PhysicalHighBootstrap
open SobolevDerivativeBounds HigherEnergyEvolution PhysicalSobolevLowering SobolevScale
open PhysicalPulseBounds PhysicalDriftLipschitz

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

attribute [local instance] FourierGalerkinSobolevBase.fastModule
  FourierGalerkinSobolevBase.fastNormed FourierGalerkinSobolevBase.fastMulAction
  FourierGalerkinSobolevBase.fastDistribMulAction
attribute [local instance] FourierGalerkinHighEnergy.fastSMul
  FourierGalerkinHighEnergy.fastBoundedSMul
  FourierGalerkinHighEnergy.fastContinuousSMul

def InitialBound (A : ℕ → ℝ) (S : Finset Frequency) (u : Space S) : Prop :=
  ∀ m, ‖realize m (field S u)‖ ≤ A m

def Solves (ν : ℝ) (f : ℝ → SmoothField) (a b : ℝ)
    (S : Finset Frequency) (u : ℝ → Space S) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt u
    (physicalRhs S ν (fun t => (realize 0 (f t)).val) t (u t)) (Icc a b) t

theorem norm_realize_zero (S : Finset Frequency) (u : Space S) :
    ‖realize 0 (field S u)‖ = ‖u‖ := by
  rw [norm_eq_underlying_of_order_zero (by norm_num), field_underlying]
  rfl

theorem stokes_norm_bound (S : Finset Frequency) (u : Space S) :
    ‖stokesVector S u‖ ≤ viscousConstant * ‖realize 2 (field S u)‖ := by
  have h := stokes_norm_le 0 (field S u)
  rw [norm_eq_underlying_of_order_zero (by norm_num), ← stokesVector_underlying] at h
  exact h

theorem initial_enstrophy_bound (A : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m)
    (S : Finset Frequency) (u : Space S) (hu : InitialBound A S u) :
    FourierGalerkinEnstrophy.energy S u ≤ viscousConstant * A 2 * A 0 := by
  have h0 : ‖u‖ ≤ A 0 := by simpa only [norm_realize_zero] using hu 0
  have h2 := (stokes_norm_bound S u).trans
    (mul_le_mul_of_nonneg_left (hu 2) viscousConstant_nonneg)
  exact (real_inner_le_norm (stokesVector S u) u).trans
    (mul_le_mul h2 h0 (norm_nonneg _) (mul_nonneg viscousConstant_nonneg (hA 2)))

theorem initial_energy_bound (m : ℕ) (A : ℕ → ℝ)
    (S : Finset Frequency) (u : Space S) (hu : InitialBound A S u) :
    energy m (field S u) ≤ derivativeEnergyConstant m * (A m) ^ 2 := by
  exact (derivative_energy_le_norm_sq m
    (SobolevLens.ofPeriodicPlanar (field S u) (smooth _) (periodic _))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu m) 2)
      (derivativeEnergyConstant_nonneg m))

def baseIntegral (ν a b A₀ A₂ M : ℝ) : ℝ :=
  2 * ((b - a) * ((A₀ ^ 2 + M ^ 2) * Real.exp (b - a)) +
    ν⁻¹ * (viscousConstant * A₂ * A₀ + ν⁻¹ * ((b - a) * M ^ 2)))

theorem baseIntegral_nonneg {ν a b A₀ A₂ M : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂) : 0 ≤ baseIntegral ν a b A₀ A₂ M := by
  unfold baseIntegral
  have ht := sub_nonneg.mpr hab
  have hC := viscousConstant_nonneg
  positivity

theorem base_integral_bound {ν a b : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    (f : ℝ → SmoothField) (hf : ContinuousOn (fun t => realize 0 (f t)) (Icc a b))
    (A : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m) (M : ℝ)
    (hM : ∀ t ∈ Icc a b, ‖realize 0 (f t)‖ ≤ M)
    (S : Finset Frequency) (u : ℝ → Space S) (hu : Solves ν f a b S u)
    (hu₀ : InitialBound A S (u a)) :
    (∫ t in a..b, ‖realize 2 (field S (u t))‖ ^ 2) ≤ baseIntegral ν a b (A 0) (A 2) M := by
  have hf0 : ContinuousOn (fun t => (realize 0 (f t)).val) (Icc a b) :=
    underlyingZero.continuous.comp_continuousOn hf
  have hM0 : ∀ t ∈ Icc a b, ‖(realize 0 (f t)).val‖ ≤ M := by
    intro t ht
    rw [← norm_eq_underlying_of_order_zero (by norm_num) (realize 0 (f t))]
    exact hM t ht
  have h := FourierGalerkinSobolevBase.h2_integral_bound S hν
    (fun t => (realize 0 (f t)).val) hab hf0 hu M hM0
  have h0 : ‖u a‖ ≤ A 0 := by simpa only [norm_realize_zero] using hu₀ 0
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hL : FourierGalerkinSobolevBase.l2Budget (u a) M a b ≤
      ((A 0) ^ 2 + M ^ 2) * Real.exp (b - a) :=
    mul_le_mul_of_nonneg_right (add_le_add_left hsq _) (Real.exp_pos _).le
  have hG : FourierGalerkinSobolevBase.enstrophyBudget S ν (u a) M a b ≤
      viscousConstant * A 2 * A 0 + ν⁻¹ * ((b - a) * M ^ 2) :=
    add_le_add_left (initial_enstrophy_bound A hA S (u a) hu₀) _
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hab))
      (mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hν.le))) (by norm_num))

/-- Every Sobolev time-integral has a bound shared by all Fourier cutoffs and
all actual solutions with the same initial-data and forcing bounds. -/
theorem uniform_integral {ν a b : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    (f : ℝ → SmoothField) (hf : ContinuousOn (fun t => realize 0 (f t)) (Icc a b))
    (A M : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m)
    (hM : ∀ m t, t ∈ Icc a b → ‖realize m (f t)‖ ≤ M m) :
    ∀ m, 2 ≤ m → ∃ J : ℝ, 0 ≤ J ∧
      ∀ (S : Finset Frequency) (u : ℝ → Space S), Solves ν f a b S u →
        InitialBound A S (u a) →
        (∫ t in a..b, ‖realize m (field S (u t))‖ ^ 2) ≤ J := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      refine ⟨baseIntegral ν a b (A 0) (A 2) (M 0),
        baseIntegral_nonneg hν hab (hA 0) (hA 2), ?_⟩
      intro S u hu hu₀
      exact base_integral_bound hν hab f hf A hA (M 0) (hM 0) S u hu hu₀
  | succ m hm ih =>
      rcases ih with ⟨J, hJ, huniform⟩
      let E₀ := derivativeEnergyConstant m * (A m) ^ 2
      have hE₀ : 0 ≤ E₀ := mul_nonneg (derivativeEnergyConstant_nonneg m) (sq_nonneg _)
      refine ⟨nextBudget m ν a b E₀ (M m) J, nextBudget_nonneg m hν hab hE₀ hJ, ?_⟩
      intro S u hu hu₀
      exact (budgets_of_integral S m hm hν hab f hu E₀ (M m) J hE₀
        (initial_energy_bound m A S (u a) hu₀) (hM m) (huniform S u hu hu₀)).2

/-- The induction produces a uniform bound at every integer Sobolev order,
without a conclusion-shaped evolution or a-priori-bound assumption. -/
theorem uniform_norm_sq {ν a b : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    (f : ℝ → SmoothField) (hf : ContinuousOn (fun t => realize 0 (f t)) (Icc a b))
    (A M : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m)
    (hM : ∀ m t, t ∈ Icc a b → ‖realize m (f t)‖ ≤ M m) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Finset Frequency) (u : ℝ → Space S), Solves ν f a b S u →
        InitialBound A S (u a) → ∀ t ∈ Icc a b, ‖realize m (field S (u t))‖ ^ 2 ≤ K := by
  let n := max 2 m
  have hn : 2 ≤ n := le_max_left _ _
  rcases uniform_integral hν hab f hf A M hA hM n hn with ⟨J, hJ, hI⟩
  let E₀ := derivativeEnergyConstant n * (A n) ^ 2
  have hE₀ : 0 ≤ E₀ := mul_nonneg (derivativeEnergyConstant_nonneg n) (sq_nonneg _)
  refine ⟨energyScale n * energyBudget n ν a b E₀ (M n) J,
    mul_nonneg (energyScale_nonneg n) (energyBudget_nonneg n _ _ _ _ _ _ hE₀), ?_⟩
  intro S u hu hu₀ t ht
  have h := (budgets_of_integral S n hn hν hab f hu E₀ (M n) J hE₀
    (initial_energy_bound n A S (u a) hu₀) (hM n) (hI S u hu hu₀)).1 t ht
  have hnorm : ‖realize m (field S (u t))‖ ≤ ‖realize n (field S (u t))‖ := by
    have hlow := lowerNat_norm_le m n (le_max_right _ _) (realize n (field S (u t)))
    rwa [lowerNat_realize] at hlow
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    ((norm_sq_le_energy n _).trans (mul_le_mul_of_nonneg_left h (energyScale_nonneg n)))

theorem uniform_norm {ν a b : ℝ} (hν : 0 < ν) (hab : a ≤ b)
    (f : ℝ → SmoothField) (hf : ContinuousOn (fun t => realize 0 (f t)) (Icc a b))
    (A M : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m)
    (hM : ∀ m t, t ∈ Icc a b → ‖realize m (f t)‖ ≤ M m) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Finset Frequency) (u : ℝ → Space S), Solves ν f a b S u →
        InitialBound A S (u a) → ∀ t ∈ Icc a b, ‖realize m (field S (u t))‖ ≤ K := by
  rcases uniform_norm_sq hν hab f hf A M hA hM m with ⟨K, hK, hbound⟩
  refine ⟨Real.sqrt K, Real.sqrt_nonneg K, ?_⟩
  intro S u hu hu₀ t ht
  exact (Real.le_sqrt (norm_nonneg _) hK).mpr (hbound S u hu hu₀ t ht)

end FlowAnalysis.FourierGalerkinUniformBounds
