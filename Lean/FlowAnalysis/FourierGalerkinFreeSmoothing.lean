module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinSobolevBase
public import FlowAnalysis.AveragedEnergyStart

@[expose] public section

/-!
# Free Galerkin smoothing with constants depending only on initial L2

The exact unforced L2 balance controls the gradient-energy integral.
At a controlled time before any positive delay the gradient energy is
bounded by its average. Two-dimensional enstrophy decay then gives
uniform delayed H1 and time-integrated H2 bounds. No initial derivative
norm appears, and every bound is independent of the Fourier cutoff.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinFreeSmoothing

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinProjection FourierGalerkinEvolution
open FourierGalerkinEnstrophy FourierGalerkinSobolevBase FiniteGalerkinODE
open VariationalGalerkinProblem AveragedEnergyStart

attribute [local irreducible] TorusSobolev.HasOrder

local instance fastModule (S : Finset Frequency) : Module ℝ (Space S) := (subspace S).module
local instance fastNormed (S : Finset Frequency) : NormedSpace ℝ (Space S) :=
  Submodule.normedSpace (subspace S)
local instance fastMulAction (S : Finset Frequency) : MulAction ℝ (Space S) :=
  (subspace S).module.toMulAction
local instance fastDistribMulAction (S : Finset Frequency) : DistribMulAction ℝ (Space S) :=
  (subspace S).module.toDistribMulAction

theorem free_energy_identity (S : Finset Frequency) {ν : ℝ} (hν : 0 ≤ ν)
    {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t) :
    ‖u b‖ ^ 2 + 2 * ν * (∫ t in a..b, energy S (u t)) = ‖u a‖ ^ 2 := by
  let w : (problem S ν hν 0 (u a)).LocalSolutionOn
      (⟨a, le_rfl, hab⟩ : Icc a b) := {
    toFun := u
    initial := rfl
    hasDerivWithinAt := fun t ht => by rw [problem_rhs]; exact hu t ht }
  have h := w.energyIdentity hab ((force S).continuous.comp continuous_const)
  change ‖u b‖ ^ 2 + 2 * (∫ t in a..b, ν * energy S (u t)) =
    ‖u a‖ ^ 2 + 2 * (∫ t in a..b, force S 0 (u t)) at h
  simp only [map_zero, zero_apply, intervalIntegral.integral_zero,
    mul_zero, add_zero] at h
  rw [intervalIntegral.integral_const_mul] at h
  linarith

theorem free_l2_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 ≤ ν)
    {u : ℝ → Space S} {a b t : ℝ}
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 s (u s)) (Icc a b) s)
    (ht : t ∈ Icc a b) : ‖u t‖ ^ 2 ≤ ‖u a‖ ^ 2 := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := free_energy_identity S hν ht.1 (fun s hs => (hu s (hsub hs)).mono hsub)
  have hI : 0 ≤ ∫ s in a..t, energy S (u s) :=
    intervalIntegral.integral_nonneg ht.1 (fun s _ => energy_nonneg S (u s))
  nlinarith

theorem free_gradient_integral_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    {u : ℝ → Space S} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t) :
    (∫ t in a..b, energy S (u t)) ≤ ‖u a‖ ^ 2 / (2 * ν) := by
  have h := free_energy_identity S hν.le hab hu
  apply (le_div_iff₀ (mul_pos (by norm_num) hν)).mpr
  nlinarith [sq_nonneg ‖u b‖]

theorem free_gradient_monotone (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    {u : ℝ → Space S} {a b s t : ℝ}
    (hu : ∀ r ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 r (u r)) (Icc a b) r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    energy S (u t) ≤ energy S (u s) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have h := energy_inequality S hν 0 hst continuousOn_const
    (fun r hr => (hu r (hsub hr)).mono hsub)
  simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    intervalIntegral.integral_zero, mul_zero, add_zero] at h
  have hI : 0 ≤ ∫ r in s..t, ‖stokesVector S (u r)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
  nlinarith

def delayedGradientBound {S : Finset Frequency} (ν : ℝ) (u₀ : Space S) (δ : ℝ) : ℝ :=
  (‖u₀‖ ^ 2 / (2 * ν)) / δ

theorem free_delayed_gradient_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    {u : ℝ → Space S} {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t) :
    ∀ t ∈ Icc c b, energy S (u t) ≤ delayedGradientBound ν (u a) (c - a) := by
  have hc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hEc : ContinuousOn (fun t => energy S (u t)) (Icc a b) :=
    ((stokesVector S).continuous.comp_continuousOn hc).inner hc
  obtain ⟨s, hs, hsmall⟩ := exists_early_controlled_value hac hcb hEc
    (fun t _ => energy_nonneg S (u t))
    (free_gradient_integral_bound S hν (hac.le.trans hcb) hu)
  intro t ht
  exact (free_gradient_monotone S hν hu ⟨hs.1, hs.2.trans hcb⟩
    ⟨hac.le.trans ht.1, ht.2⟩ (hs.2.trans ht.1)).trans hsmall

theorem free_delayed_h1_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    {u : ℝ → Space S} {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc c b) :
    ‖realize 1 (field S (u t))‖ ^ 2 ≤
      3 * (‖u a‖ ^ 2 + delayedGradientBound ν (u a) (c - a)) := by
  apply (FourierGalerkinSobolevBase.h1_norm_sq_le S (u t)).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (free_l2_bound S hν.le hu ⟨hac.le.trans ht.1, ht.2⟩)
      (free_delayed_gradient_bound S hν hac hcb hu t ht)) (by norm_num)

theorem free_delayed_stokes_integral_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    {u : ℝ → Space S} {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t) :
    (∫ t in c..b, ‖stokesVector S (u t)‖ ^ 2) ≤
      ν⁻¹ * delayedGradientBound ν (u a) (c - a) := by
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have h := energy_inequality S hν 0 hcb continuousOn_const
    (fun r hr => (hu r (hsub hr)).mono hsub)
  simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    intervalIntegral.integral_zero, mul_zero, add_zero] at h
  have hc := free_delayed_gradient_bound S hν hac hcb hu c ⟨le_rfl, hcb⟩
  have h' : ν * (∫ t in c..b, ‖stokesVector S (u t)‖ ^ 2) ≤
      delayedGradientBound ν (u a) (c - a) := by linarith [energy_nonneg S (u b)]
  calc
    _ = ν⁻¹ * (ν * ∫ t in c..b, ‖stokesVector S (u t)‖ ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hν.le)

theorem free_delayed_h2_integral_bound (S : Finset Frequency) {ν : ℝ} (hν : 0 < ν)
    {u : ℝ → Space S} {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t) :
    (∫ t in c..b, ‖realize 2 (field S (u t))‖ ^ 2) ≤
      2 * ((b - c) * ‖u a‖ ^ 2 + ν⁻¹ * delayedGradientBound ν (u a) (c - a)) := by
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have hc : ContinuousOn u (Icc c b) := fun t ht => ((hu t (hsub ht)).mono hsub).continuousWithinAt
  have hA : ContinuousOn (fun t => stokesVector S (u t)) (Icc c b) :=
    (stokesVector S).continuous.comp_continuousOn hc
  have hH : ContinuousOn (fun t => realize 2 (field S (u t))) (Icc c b) :=
    (realizeMap S 2).continuous.comp_continuousOn hc
  have huI : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume c b :=
    ContinuousOn.intervalIntegrable_of_Icc hcb (hc.norm.pow 2)
  have hAI : IntervalIntegrable (fun t => ‖stokesVector S (u t)‖ ^ 2) volume c b :=
    ContinuousOn.intervalIntegrable_of_Icc hcb (hA.norm.pow 2)
  have hHI : IntervalIntegrable (fun t => ‖realize 2 (field S (u t))‖ ^ 2) volume c b :=
    ContinuousOn.intervalIntegrable_of_Icc hcb (hH.norm.pow 2)
  have hL : (∫ t in c..b, ‖u t‖ ^ 2) ≤ (b - c) * ‖u a‖ ^ 2 := by
    calc
      _ ≤ ∫ _ in c..b, ‖u a‖ ^ 2 := intervalIntegral.integral_mono_on hcb huI
        intervalIntegrable_const (fun t ht => free_l2_bound S hν.le hu (hsub ht))
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hpoint : (∫ t in c..b, ‖realize 2 (field S (u t))‖ ^ 2) ≤
      ∫ t in c..b, 2 * (‖u t‖ ^ 2 + ‖stokesVector S (u t)‖ ^ 2) :=
    intervalIntegral.integral_mono_on hcb hHI ((huI.add hAI).const_mul 2)
      (fun t _ => FourierGalerkinSobolevBase.h2_norm_sq_le S (u t))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add huI hAI] at hpoint
  exact hpoint.trans (mul_le_mul_of_nonneg_left
    (add_le_add hL (free_delayed_stokes_integral_bound S hν hac hcb hu)) (by norm_num))

end FlowAnalysis.FourierGalerkinFreeSmoothing
