module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ScaleContinuity
public import FlowAnalysis.PhysicalFreePulse

/-!
# Stability along the shifted free trajectory

The high norm of a shifted reference solution need not stay bounded as
the duration tends to zero. In the energy estimate it is multiplied by
the duration of the free interval. The resulting product is uniformly
bounded, which permits perturbation of the incoming field in Hᵐ alone.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.UniformQuadratic

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalDifferenceEnergy HigherEnergyEvolution DerivativeEnergyNorm PhysicalControlWords
open ShiftedHighBound ShiftedRemainderFromFree PhysicalFreePulse PhysicalPulseBounds
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

private theorem rate_le (m : ℕ) {M δ B : ℝ} (hδ : δ ≤ 1) (hB : M*δ ≤ B) :
    2 * stabilityRate m M 1 * δ ≤ 2 * stabilityRate m B 1 := by
  have hbg : backgroundCoefficient m 1 * (M*δ) ≤ backgroundCoefficient m 1 * B :=
    mul_le_mul_of_nonneg_left hB (backgroundCoefficient_nonneg m zero_le_one)
  have hc := mul_le_mul_of_nonneg_left hδ (cubicCoefficient_nonneg m)
  unfold stabilityRate backgroundCoefficient at *
  linarith

/-- A radius independent of the particular interval and the reference
solution, provided the product of duration and high norm stays bounded. -/
theorem stable_scaled (m : ℕ) (hm : 4 ≤ m) {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (hν : 0 ≤ ν) {B ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {δ M : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ M → M*δ ≤ B →
      ∀ u v : SmoothField, u ∈ solenoidalFields → v ∈ solenoidalFields →
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (D.curve v t)‖ ≤ M) →
      ‖realize m u - realize m v‖ < ρ →
      ‖realize m (D.curve u δ) - realize m (D.curve v δ)‖ < ε := by
  let η := min (ε^2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let size := fun r : ℝ => Real.exp (2 * stabilityRate m B 1) * (comparisonConstant m * r)^2
  have hc : Continuous size := by unfold size; fun_prop
  have hzero : size 0 < η := by simpa [size] using hη
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, size r < η :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds hzero))
  obtain ⟨ρ,hρ,hsize⟩ := (eventually_mem_nhdsWithin.and hn).exists
  refine ⟨ρ,hρ,?_⟩
  intro δ M hδ hδ₁ hM hB u v hu hv hb hx
  let E := fun t => energyNorm m (realize m (difference D u v t)) ^ 2
  let F := E ∘ clamp δ
  have hE : ContinuousOn E (Icc 0 δ) :=
    fun t ht => (energy_hasDerivAt D m u v hu hv ht.1).continuousAt.continuousWithinAt
  have hF : Continuous F := hE.comp_continuous (clamp_continuous δ) (clamp_mem hδ.le)
  have hF₀ : F 0 ≤ (comparisonConstant m * ρ)^2 := by
    unfold F E
    rw [Function.comp_apply,clamp_eq (left_mem_Icc.mpr hδ.le),difference_initial,map_sub]
    exact pow_le_pow_left₀ (energyNorm_nonneg _ _) ((energyNorm_le _ _).trans
      (mul_le_mul_of_nonneg_left hx.le (comparisonConstant_nonneg _))) 2
  have he : Real.exp (2*stabilityRate m M 1 * δ) * (F 0 + ∫ _t in Icc (0:ℝ) δ, (0:ℝ)) < η := by
    rw [integral_zero,add_zero]
    exact (mul_le_mul (Real.exp_le_exp.mpr (rate_le m hδ₁ hB))
      hF₀ (sq_nonneg _) (Real.exp_pos _).le).trans_lt hsize
  have hFδ : F δ < η := by
    refine ScaleContinuity.below_with_initial ∅ hδ.le
      (mul_nonneg (by norm_num) (stabilityRate_nonneg m hM zero_le_one))
      (min_le_right _ _) hF (sq_nonneg _) integrableOn_zero
      (fun _ => le_rfl) (fun _ _ _ => continuousAt_const) ?_ he
    intro t ht _ hdiff
    have heq : E =ᶠ[𝓝 t] F := (clamp_eventually_eq ht).symm.fun_comp E
    rw [← heq.eq_of_nhds] at hdiff ⊢
    have hn := norm_realize_le_energyNorm m (difference D u v t)
    have hd : ‖realize m (difference D u v t)‖ ≤ 1 := by
      unfold E at hdiff
      nlinarith
    rw [add_zero]
    exact ⟨_,(energy_hasDerivAt D m u v hu hv ht.1.le).congr_of_eventuallyEq heq.symm,
      energy_derivative_bound D m hm u v hu hv hν hM zero_le_one
        (hb t (Ioo_subset_Icc_self ht)) hd⟩
  have hend : E δ < ε^2 := by
    rw [show E δ = F δ by rw [show F = E ∘ clamp δ from rfl,Function.comp_apply,
      clamp_eq (right_mem_Icc.mpr hδ.le)]]
    exact hFδ.trans_le (min_le_left _ _)
  rw [← map_sub]
  apply (norm_realize_le_energyNorm m _).trans_lt
  change energyNorm m (realize m (difference D u v δ)) < ε
  unfold E at hend
  nlinarith

/-- The large shift cancels in the remainder. Multiplication by δ
bounds the contribution of its size δ^(-1/2) to the stability exponent. -/
theorem high_estimate (n : ℕ) (hn : 4 ≤ n) {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (hν : 0 ≤ ν) (v ζ : SmoothField) (hv : v ∈ solenoidalFields)
    (hζ : ζ ∈ solenoidalFields) {δ : ℝ} (hδ : 0 < δ)
    (hs : δ ≤ shiftedThreshold n ζ (smooth _) (periodic _) ν ‖realize n v‖) :
    ∃ M : ℝ, 0 ≤ M ∧
      M*δ ≤ shiftedUniformBound n ζ (smooth _) (periodic _) ν ‖realize n v‖ +
        ‖realize n ζ‖ ∧
      ∀ t ∈ Icc 0 δ, ‖realize n (physicalCurve D v ζ δ t)‖ ≤ M := by
  let H := shiftedUniformBound n ζ (smooth _) (periodic _) ν ‖realize n v‖
  have hH : 0 ≤ H := uniformHighBound_nonneg _ _ _ _
  have hδ₁ := hs.trans (shiftedThreshold_le_one _ _ _ _ _ _)
  have hr := Real.sqrt_pos.mpr hδ
  have hi := shiftedInitial_divergence v ζ δ hv hζ
  have hb := high_norm_le_of_physical_free_sqrt n hn ζ v (physicalCurve D v ζ δ)
    hδ hν hζ (D.divergence _ hi) (physicalCurve_initial D v ζ δ) hs
    (fun t ht => (D.hasDerivAt _ hi n t ht.1).differentiableAt)
    (fun t ht => SmoothFreeEvolution.residual_eq_zero D n _ hi t ht.1)
  refine ⟨H + (Real.sqrt δ)⁻¹ * ‖realize n ζ‖,by positivity,?_,?_⟩
  · have he : (Real.sqrt δ)⁻¹ * δ = Real.sqrt δ := by
      field_simp
      nlinarith [Real.sq_sqrt hδ.le]
    rw [add_mul,mul_right_comm (Real.sqrt δ)⁻¹,he]
    exact add_le_add (mul_le_of_le_one_right hH hδ₁)
      (mul_le_of_le_one_left (norm_nonneg _) ((Real.sqrt_le_one).mpr hδ₁))
  · intro t ht
    have h := hb (t/δ) ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
    rw [realize_remainder,Real.sq_sqrt hδ.le,mul_div_cancel₀ _ hδ.ne'] at h
    calc
      _ ≤ ‖realize n (physicalCurve D v ζ δ t) - (Real.sqrt δ)⁻¹ • realize n ζ‖ +
          ‖(Real.sqrt δ)⁻¹ • realize n ζ‖ := norm_le_norm_sub_add _ _
      _ ≤ H + (Real.sqrt δ)⁻¹ * ‖realize n ζ‖ :=
        add_le_add h (by rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)])

end ControlFoundations.UniformQuadratic
