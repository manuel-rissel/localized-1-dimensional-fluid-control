module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinEnstrophy
public import FlowAnalysis.SobolevEllipticEnergy

@[expose] public section

/-!
# Uniform H1 and time-integrated H2 bounds for actual Galerkin curves

These are the base estimates for the two-dimensional Sobolev bootstrap.
They combine the genuine coefficient equation, L2 energy, enstrophy, and
the inhomogeneous elliptic estimate. Every constant is independent of the
finite Fourier cutoff and includes the spatial mean.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinSobolevBase

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinProjection FourierGalerkinEvolution
open FourierGalerkinEnstrophy FiniteGalerkinODE VariationalGalerkinProblem

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastModule (S : Finset Frequency) : Module ℝ (Space S) := (subspace S).module
local instance fastNormed (S : Finset Frequency) : NormedSpace ℝ (Space S) :=
  Submodule.normedSpace (subspace S)
local instance fastMulAction (S : Finset Frequency) : MulAction ℝ (Space S) :=
  (subspace S).module.toMulAction
local instance fastDistribMulAction (S : Finset Frequency) : DistribMulAction ℝ (Space S) :=
  (subspace S).module.toDistribMulAction

theorem h1_norm_sq_le (S : Finset Frequency) (u : Space S) :
    ‖realize 1 (field S u)‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + energy S u) := by
  have h := SobolevEllipticEnergy.h1_norm_sq_le (field S u)
  rw [EnstrophyEvolution.velocity_eq_realize, field_underlying,
    ← energy_eq_gradientEnergy] at h
  exact h

theorem h2_norm_sq_le (S : Finset Frequency) (u : Space S) :
    ‖realize 2 (field S u)‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖stokesVector S u‖ ^ 2) := by
  have h := SobolevEllipticEnergy.h2_norm_sq_le (field S u)
  rw [EnstrophyEvolution.velocity_eq_realize, field_underlying,
    EnstrophyEvolution.stokes_eq_viscous] at h
  change ‖realize 2 (field S u)‖ ^ 2 ≤
    2 * (‖u.val‖ ^ 2 + ‖(PhysicalDriftLipschitz.stokes 0 (field S u)).val‖ ^ 2) at h
  rw [← stokesVector_underlying] at h
  exact h

def l2Budget {S : Finset Frequency} (u₀ : Space S) (M a b : ℝ) : ℝ :=
  (‖u₀‖ ^ 2 + M ^ 2) * Real.exp (b - a)

def enstrophyBudget (S : Finset Frequency) (ν : ℝ) (u₀ : Space S) (M a b : ℝ) : ℝ :=
  energy S u₀ + ν⁻¹ * ((b - a) * M ^ 2)

/-- Every solution of the physical finite equation has the uniform L2 bound. -/
theorem l2_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 ≤ ν) (f : ℝ → TorusL2)
    {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖u t‖ ^ 2 ≤ l2Budget (u a) M a b := by
  let w : (problem S ν hν f (u a)).LocalSolutionOn
      (⟨a, le_rfl, hab⟩ : Icc a b) := {
    toFun := u
    initial := rfl
    hasDerivWithinAt := fun s hs => by rw [problem_rhs]; exact hu s hs }
  have h := w.norm_sq_le_forcing_bound hab M
    (fun s hs => (force_norm_le S (f s)).trans (hM s hs)) t ht
  change ‖u t‖ ^ 2 ≤ (‖u a‖ ^ 2 + M ^ 2) * Real.exp (t - a) at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub_right ht.2 a)) (by positivity))

theorem forcing_integral_bound (f : ℝ → TorusL2) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    (∫ t in a..b, ‖f t‖ ^ 2) ≤ (b - a) * M ^ 2 := by
  calc
    _ ≤ ∫ _ in a..b, M ^ 2 := intervalIntegral.integral_mono_on hab
      (ContinuousOn.intervalIntegrable_of_Icc hab (hf.norm.pow 2)) intervalIntegrable_const
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2)
    _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]

/-- Gradient energy is bounded and genuine Stokes energy is time integrable. -/
theorem enstrophy_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν) (f : ℝ → TorusL2)
    {u : ℝ → Space S} {a b : ℝ} (_hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    energy S (u t) + ν * ∫ s in a..t, ‖stokesVector S (u s)‖ ^ 2 ≤
      enstrophyBudget S ν (u a) M a b := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have he := energy_inequality S hν f ht.1 (hf.mono hsub)
    (fun s hs => (hu s (hsub hs)).mono hsub)
  have hf' := forcing_integral_bound f ht.1 (hf.mono hsub) M (fun s hs => hM s (hsub hs))
  have htime : (t - a) * M ^ 2 ≤ (b - a) * M ^ 2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (sq_nonneg _)
  exact he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (hf'.trans htime) (inv_nonneg.mpr hν.le)) _)

theorem gradient_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν) (f : ℝ → TorusL2)
    {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    energy S (u t) ≤ enstrophyBudget S ν (u a) M a b := by
  have hn : 0 ≤ ∫ s in a..t, ‖stokesVector S (u s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg hν.le hn)).trans
    (enstrophy_bound S hν f hab hf hu M hM ht)

theorem stokes_integral_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    (f : ℝ → TorusL2) {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    (∫ t in a..b, ‖stokesVector S (u t)‖ ^ 2) ≤
      ν⁻¹ * enstrophyBudget S ν (u a) M a b := by
  have h := enstrophy_bound S hν f hab hf hu M hM (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have h' : ν * (∫ t in a..b, ‖stokesVector S (u t)‖ ^ 2) ≤
      enstrophyBudget S ν (u a) M a b := by linarith [energy_nonneg S (u b)]
  calc
    _ = ν⁻¹ * (ν * ∫ t in a..b, ‖stokesVector S (u t)‖ ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hν.le)

theorem h1_uniform_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    (f : ℝ → TorusL2) {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖realize 1 (field S (u t))‖ ^ 2 ≤
      3 * (l2Budget (u a) M a b + enstrophyBudget S ν (u a) M a b) :=
  (h1_norm_sq_le S (u t)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (l2_bound S hν.le f hab hu M hM ht)
      (gradient_bound S hν f hab hf hu M hM ht)) (by norm_num))

/-- The cutoff-independent H2 integral is the coefficient bound needed
for the critical H2 energy Gronwall estimate. -/
theorem h2_integral_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    (f : ℝ → TorusL2) {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν f t (u t)) (Icc a b) t)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    (∫ t in a..b, ‖realize 2 (field S (u t))‖ ^ 2) ≤
      2 * ((b - a) * l2Budget (u a) M a b + ν⁻¹ * enstrophyBudget S ν (u a) M a b) := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hA : ContinuousOn (fun t => stokesVector S (u t)) (Icc a b) :=
    (stokesVector S).continuous.comp_continuousOn hc
  have hH : ContinuousOn (fun t => realize 2 (field S (u t))) (Icc a b) :=
    (realizeMap S 2).continuous.comp_continuousOn hc
  have huI : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hc.norm.pow 2)
  have hAI : IntervalIntegrable (fun t => ‖stokesVector S (u t)‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hA.norm.pow 2)
  have hHI : IntervalIntegrable (fun t => ‖realize 2 (field S (u t))‖ ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hH.norm.pow 2)
  have hL : (∫ t in a..b, ‖u t‖ ^ 2) ≤ (b - a) * l2Budget (u a) M a b := by
    calc
      _ ≤ ∫ _ in a..b, l2Budget (u a) M a b :=
        intervalIntegral.integral_mono_on hab huI intervalIntegrable_const
          (fun t ht => l2_bound S hν.le f hab hu M hM ht)
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hpoint : (∫ t in a..b, ‖realize 2 (field S (u t))‖ ^ 2) ≤
      ∫ t in a..b, 2 * (‖u t‖ ^ 2 + ‖stokesVector S (u t)‖ ^ 2) :=
    intervalIntegral.integral_mono_on hab hHI ((huI.add hAI).const_mul 2)
      (fun t _ => h2_norm_sq_le S (u t))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add huI hAI] at hpoint
  exact hpoint.trans (mul_le_mul_of_nonneg_left
    (add_le_add hL (stokes_integral_bound S hν f hab hf hu M hM)) (by norm_num))

end FlowAnalysis.FourierGalerkinSobolevBase
