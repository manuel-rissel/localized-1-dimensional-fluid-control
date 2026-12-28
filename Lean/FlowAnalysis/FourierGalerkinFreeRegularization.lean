module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinDelayedHighEnergy

@[expose] public section

/-!
# Uniform all-order free Galerkin smoothing from bounded L2 data

For each positive delay and each integer Sobolev order there is a single
bound for every finite Fourier cutoff and every actual free coefficient
solution whose initial L2 energy is bounded. The induction uses half of
the available delay at each step. Its constants therefore do not depend
on any higher norm of the initial data.
-/

noncomputable section

namespace FlowAnalysis.FourierGalerkinFreeRegularization

open Set MeasureTheory FourierLeray TorusFourier TorusSobolev RealSmoothSobolev
open FourierGalerkinSpace FourierGalerkinForms FourierGalerkinEvolution
open FourierGalerkinFreeSmoothing FourierGalerkinDelayedHighEnergy
open FourierSobolevEnergy PhysicalHighBootstrap HigherEnergyEvolution

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

attribute [local instance] FourierGalerkinSobolevBase.fastModule
  FourierGalerkinSobolevBase.fastNormed FourierGalerkinSobolevBase.fastMulAction
  FourierGalerkinSobolevBase.fastDistribMulAction
  FourierGalerkinHighEnergy.fastSMul FourierGalerkinHighEnergy.fastBoundedSMul
  FourierGalerkinHighEnergy.fastContinuousSMul

theorem exists_uniform_bounds_succ (ν : ℝ) (hν : 0 < ν) (a b R : ℝ) (hR : 0 ≤ R)
    (n : ℕ) : ∀ c : ℝ, a < c → c ≤ b → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Finset Frequency) (u : ℝ → Space S),
        (∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t) →
        ‖u a‖ ^ 2 ≤ R →
        (∀ t ∈ Icc c b, ‖realize (n + 1) (field S (u t))‖ ^ 2 ≤ K) ∧
        (∫ t in c..b, ‖realize (n + 1 + 1) (field S (u t))‖ ^ 2) ≤ K := by
  induction n with
  | zero =>
    intro c hac hcb
    let G := (R / (2 * ν)) / (c - a)
    let K₁ := 3 * (R + G)
    let K₂ := 2 * ((b - c) * R + ν⁻¹ * G)
    have hG : 0 ≤ G := div_nonneg (div_nonneg hR (by positivity)) (sub_nonneg.mpr hac.le)
    have hK₁ : 0 ≤ K₁ := mul_nonneg (by norm_num) (add_nonneg hR hG)
    refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
    intro S u hu hi
    have hgradient : delayedGradientBound ν (u a) (c - a) ≤ G :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hi (by positivity)) (sub_nonneg.mpr hac.le)
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (free_delayed_h1_bound S hν hac hcb hu ht).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hi hgradient) (by norm_num)).trans
          (le_max_left K₁ K₂))
    · apply (free_delayed_h2_integral_bound S hν hac hcb hu).trans
      apply le_trans _ (le_max_right K₁ K₂)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hcb))
          (mul_le_mul_of_nonneg_left hgradient (inv_nonneg.mpr hν.le))) (by norm_num)
  | succ n ih =>
    intro c hac hcb
    let d := (a + c) / 2
    have had : a < d := by dsimp [d]; linarith
    have hdc : d < c := by dsimp [d]; linarith
    obtain ⟨J, hJ, hprevious⟩ := ih d had (hdc.le.trans hcb)
    let K₁ := energyScale (n + 2) * delayedEnergyBudget (n + 2) ν d b c J
    let K₂ := delayedNextBudget (n + 2) ν d b c J
    have hK₁ : 0 ≤ K₁ := mul_nonneg (energyScale_nonneg _)
      (delayedEnergyBudget_nonneg _ hdc.le hJ)
    refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
    intro S u hu hi
    have hprev := (hprevious S u hu hi).2
    have hsub : Icc d b ⊆ Icc a b := Icc_subset_Icc_left had.le
    have hstep := delayed_budgets_of_integral S (n + 2) (by omega) hν hdc hcb
      (fun t ht => (hu t (hsub ht)).mono hsub) J hJ hprev
    refine ⟨?_, hstep.2.trans (le_max_right K₁ K₂)⟩
    intro t ht
    exact (norm_sq_le_energy (n + 2) (field S (u t))).trans
      ((mul_le_mul_of_nonneg_left (hstep.1 t ht) (energyScale_nonneg _)).trans
        (le_max_left K₁ K₂))

/-- Actual all-order positive-time regularization, uniformly over the
Galerkin cutoff and over a bounded set of actual L2 initial states. -/
theorem exists_uniform_bounds (ν : ℝ) (hν : 0 < ν) (a b R : ℝ) (hR : 0 ≤ R)
    (m : ℕ) (c : ℝ) (hac : a < c) (hcb : c ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset Frequency) (u : ℝ → Space S),
      (∀ t ∈ Icc a b, HasDerivWithinAt u (physicalRhs S ν 0 t (u t)) (Icc a b) t) →
      ‖u a‖ ^ 2 ≤ R →
      (∀ t ∈ Icc c b, ‖realize m (field S (u t))‖ ^ 2 ≤ K) ∧
      (∫ t in c..b, ‖realize (m + 1) (field S (u t))‖ ^ 2) ≤ K := by
  cases m with
  | succ n => exact exists_uniform_bounds_succ ν hν a b R hR n c hac hcb
  | zero =>
    obtain ⟨K, hK, hbound⟩ := exists_uniform_bounds_succ ν hν a b R hR 0 c hac hcb
    refine ⟨max K ((b - c) * K), hK.trans (le_max_left _ _), ?_⟩
    intro S u hu hi
    have h := (hbound S u hu hi).1
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
    have hc : ContinuousOn u (Icc c b) :=
      fun t ht => ((hu t (hsub ht)).mono hsub).continuousWithinAt
    have hH : ContinuousOn (fun t => ‖realize 1 (field S (u t))‖ ^ 2) (Icc c b) :=
      ((realizeMap S 1).continuous.comp_continuousOn hc).norm.pow 2
    refine ⟨?_, ?_⟩
    · intro t ht
      have hmono : ‖realize 0 (field S (u t))‖ ≤ ‖realize 1 (field S (u t))‖ :=
        SobolevScale.norm_ofSmoothVector_mono (by decide : 0 ≤ 1)
          (SobolevLens.ofPeriodicPlanar (field S (u t)) (smooth _) (periodic _))
      exact ((pow_le_pow_left₀ (norm_nonneg _) hmono 2).trans (h t ht)).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right K ((b - c) * K))
      calc
        _ ≤ ∫ _ in c..b, K := intervalIntegral.integral_mono_on hcb
          (hH.intervalIntegrable_of_Icc hcb) intervalIntegrable_const h
        _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]

end FlowAnalysis.FourierGalerkinFreeRegularization
