module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalDifferenceEnergy
public import FlowAnalysis.PhysicalPhaseSpace

/-!
# Smooth linearized Euler estimates in every Sobolev order

The fixed-background estimate contains no lower bound on the integer order.
We keep its homogeneous form for differences of solutions started at
different times. No assumption about a bounded transport generator is needed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointDual

open FlowAnalysis PhysicalPhaseSpace RealSmoothSobolev TorusSobolev
open Set CoreTransportSobolev MixedLinearity DerivativeEnergyNorm
open HigherEnergyEvolution HigherEnergySobolevBridge FourierSobolevEnergy
open FixedBackgroundEnergy BoundedDerivative SobolevLens PeriodicSobolev

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

abbrev Plane := ℝ × ℝ

def interaction (m : ℕ) (Y : SmoothField) : SmoothField →ₗ[ℝ] Sobolev (m : ℝ) where
  toFun v := projectedMixed m Y v (smooth _) (smooth _) (periodic _) (periodic _)
  map_add' u v := projectedMixed_add_right m Y u v
    (smooth _) (smooth _) (smooth _) (periodic _) (periodic _) (periodic _)
  map_smul' c v := projectedMixed_smul_right m Y v
    (smooth _) (smooth _) (periodic _) (periodic _) c

def rate (m : ℕ) (Y : SmoothField) :=
  backgroundCoefficient m ‖realize (m+3) Y‖

theorem rate_nonneg (m : ℕ) (Y : SmoothField) : 0 ≤ rate m Y :=
  backgroundCoefficient_nonneg m (norm_nonneg _)

private theorem derivative_energy (m : ℕ) (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (W : ℝ → SmoothField) {t : ℝ} (hs : W t ∈ solenoidalFields)
    (hd : HasDerivAt (fun s => realize m (W s)) (-interaction m Y (W t)) t) :
    ∃ d, HasDerivAt (fun s => energyNorm m (realize m (W s)) ^ 2) d t ∧
      d ≤ (2 * rate m Y) * energyNorm m (realize m (W t)) ^ 2 := by
  have h := energyEnvelope_hasDerivAt m (fun s => (W s : Plane → Plane))
    (fun s => smooth _) (fun s => periodic _)
    (fun a => multiDerivative m a (-interaction m Y (W t))) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev m a
      (fun s => (W s : Plane → Plane)) (fun s => smooth _) (fun s => periodic _) hd)
  simp only [← energyNorm_realize_sq] at h
  refine ⟨_,h,?_⟩
  have hp := fixed_background_derivative_energy_bound m Y (W t)
    (smooth _) (smooth _) (periodic _) (periodic _) hY hs
  change 2 * energyScale m * (∑ a : MultiIndex m,
    (inner ℂ (multiDerivative m a (-projectedMixed m Y (W t) (smooth _) (smooth _)
      (periodic _) (periodic _))) _).re) ≤ _
  simp only [map_neg, multiDerivative_projectedMixed, inner_neg_left, Complex.neg_re,
    Finset.sum_neg_distrib]
  change 2 * energyScale m * (-backgroundDerivativePairing m Y (W t)
    (smooth _) (smooth _) (periodic _) (periodic _)) ≤ _
  have hneg : 0 ≤ 2 * energyScale m := mul_nonneg zero_le_two (energyScale_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hp) hneg).trans ?_
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_realize_le_energyNorm m (W t)) 2) (mul_nonneg zero_le_two (rate_nonneg m Y))
  refine le_trans (le_of_eq ?_) hb
  unfold rate backgroundCoefficient
  change 2 * energyScale m * (_ * ‖realize (m+3) Y‖ * ‖realize m (W t)‖ ^ 2) = _
  ring

/-- Stability on any translated interval for a homogeneous solution. -/
theorem homogeneous (m : ℕ) (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    {a b T : ℝ} (hab : a ≤ b) (hlen : b-a ≤ T)
    (W : ℝ → SmoothField)
    (hs : ∀ t ∈ Icc a b, W t ∈ solenoidalFields)
    (hd : ∀ t ∈ Icc a b, HasDerivAt (fun s => realize m (W s)) (-interaction m Y (W t)) t) :
    ‖realize m (W b)‖ ≤
      (Real.exp (rate m Y * T) * comparisonConstant m) * ‖realize m (W a)‖ := by
  let E : ℝ → ℝ := fun t => energyNorm m (realize m (W t)) ^ 2
  have he (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (deriv E t) t ∧
      deriv E t ≤ (2 * rate m Y) * E t := by
    obtain ⟨d,h,hb⟩ := derivative_energy m Y hY W (hs t ht) (hd t ht)
    rw [show deriv E t = d from h.deriv]
    exact ⟨h,hb⟩
  have hc : ContinuousOn E (Icc a b) :=
    fun t ht => (he t ht).1.continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Ico a b, deriv E t ≤ (2 * rate m Y) * E t + 0 :=
    fun t ht => by simpa only [add_zero] using (he t ⟨ht.1, ht.2.le⟩).2
  have hg := le_gronwallBound_of_liminf_deriv_right_le hc
    (fun t ht r hr => (he t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt.liminf_right_slope_le hr)
    (le_refl (E a)) hbound b (right_mem_Icc.mpr hab)
  simp only [gronwallBound_ε0, E] at hg
  have hexp : Real.exp ((2 * rate m Y) * (b-a)) =
      Real.exp (rate m Y * (b-a)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hg
  have hE : energyNorm m (realize m (W b)) ≤
      Real.exp (rate m Y * (b-a)) * energyNorm m (realize m (W a)) := by
    apply (sq_le_sq₀ (energyNorm_nonneg m _)
      (mul_nonneg (Real.exp_pos _).le (energyNorm_nonneg m _))).mp
    simpa only [mul_pow, mul_comm] using hg
  rw [mul_assoc]
  exact (norm_realize_le_energyNorm _ _).trans (hE.trans
    (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen (rate_nonneg _ _)))
      (energyNorm_le m _) (energyNorm_nonneg _ _) (Real.exp_pos _).le))

end ControlFoundations.AdjointDual
