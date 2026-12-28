module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointEvolutionPulse
public import ControlFoundations.AdjointReference

/-!
# Affine return and short-time estimates for the general background

Solving the affine equation with source −ν A Y allows the signed clock
to cancel the viscous contribution at the terminal time. The injected
homogeneous solution then gives the transported increment.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointEvolution

open FlowAnalysis Set Filter RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalForcedReference CoreTransportSobolev PhysicalQuadratic MixedLinearity
open PhysicalHydrodynamicRemainder PhysicalHydrodynamicConvergence
open InjectedReturn ReturnClock
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 650000

variable {ν : ℝ}

def Homogeneous (Y : SmoothField) (W : ℝ → SmoothField) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, W t ∈ solenoidalFields) ∧
  ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun r => realize n (W r))
      (-projectedMixed n Y (W t) (smooth _) (smooth _) (periodic _) (periodic _)) t

theorem return_solution (ν : ℝ) (Y v : SmoothField) (hY : Y ∈ solenoidalFields)
    (hv : v ∈ solenoidalFields) (W : ℝ → SmoothField) (hW : Homogeneous Y W) (a : ℝ) :
    ∃ V : ℝ → SmoothField, V 0 = v ∧ V 1 = v + a • W 1 ∧
      (∀ t, V t ∈ solenoidalFields) ∧
      ∀ n : ℕ, ∀ t : ℝ, HasDerivAt (fun r => realize n (V r))
        (source n (TwoPulse.correction ν Y) W a t -
          projectedMixed n (background Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _)) t := by
  let K := TwoPulse.correction ν Y
  obtain ⟨A,hA₀,hAd,hA⟩ := AdjointReference.exists_affine Y v K hY hv
    (TwoPulse.correction_solenoidal ν Y hY)
  let V : ℝ → SmoothField := fun t => A (returnClock t) + injected W a t
  refine ⟨V,?_,?_,?_,?_⟩
  · simp only [V,returnClock_zero,hA₀,injected,injectionClock_zero,mul_zero,zero_smul,add_zero]
  · simp only [V,returnClock_one,hA₀,injected,injectionClock_one,inboundClock_one,mul_one]
  · intro t
    exact solenoidalFields.add_mem (hAd _ (LinearizedReturn.returnClock_mem_Icc t))
      (solenoidalFields.smul_mem _ (hW.1 _ (inboundClock_mem_Icc t)))
  intro n t
  have hr : HasDerivAt (fun r => realize n (A (returnClock r)))
      (returnPulse t • realize n K - projectedMixed n (background Y t) (A (returnClock t))
        (smooth _) (smooth _) (periodic _) (periodic _)) t := by
    have h := (hA n _ (LinearizedReturn.returnClock_mem_Icc t)).scomp t (returnClock_hasDerivAt t)
    have he : projectedMixed n (background Y t) (A (returnClock t))
        (smooth _) (smooth _) (periodic _) (periodic _) =
        returnPulse t • projectedMixed n Y (A (returnClock t))
          (smooth _) (smooth _) (periodic _) (periodic _) :=
      projectedMixed_smul_left n Y _ (smooth _) (smooth _) (periodic _) (periodic _) _
    rw [he]
    simpa only [Function.comp_def,smul_sub] using h
  have hi := injected_hasDerivAt n Y W a (hW.2 n) t
  have he : projectedMixed n (background Y t) (V t)
      (smooth _) (smooth _) (periodic _) (periodic _) =
      projectedMixed n (background Y t) (A (returnClock t))
        (smooth _) (smooth _) (periodic _) (periodic _) +
      projectedMixed n (background Y t) (injected W a t)
        (smooth _) (smooth _) (periodic _) (periodic _) :=
    projectedMixed_add_right n (background Y t) (A (returnClock t)) (injected W a t)
      (smooth _) (smooth _) (smooth _) (periodic _) (periodic _) (periodic _)
  rw [he,source]
  simp only [V,map_add]
  change HasDerivAt _
    (returnPulse t • realize n K + _ - _) t
  convert hr.fun_add hi using 1
  abel

/-- At any Sobolev order a single bound for the leading excursion
works for every smooth starting state and every injection amplitude. -/
theorem limits (hν : 0 < ν) (m : ℕ) (hm : 2 ≤ m) (Y : SmoothField)
    (hY : Y ∈ solenoidalFields) (W : ℝ → SmoothField) (hW : Homogeneous Y W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : SmoothField, ∀ hv : v ∈ solenoidalFields, ∀ a : ℝ,
      Tendsto (fun δ => realize m ((reference hν Y (W 0) v hv a δ).state δ))
        (𝓝[>] 0) (𝓝 (realize m v + a • realize m (W 1))) ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 δ,
        δ * ‖realize m ((reference hν Y (W 0) v hv a δ).state t)‖ ≤ B := by
  let U := background Y
  obtain ⟨A,hA,hU⟩ := exists_realize_bound m U (backgroundDerivative m Y)
    (fun t _ => background_hasDerivAt m Y t)
  refine ⟨A+1,by positivity,?_⟩
  intro v hv a
  obtain ⟨V,hV₀,hV₁,hVd,hV⟩ := return_solution ν Y v hY hv W hW a
  let R := reference hν Y (W 0) v hv a
  let g := fun n => source n (TwoPulse.correction ν Y) W a
  let d := fun n t => g n t - projectedMixed n (U t) (V t)
    (smooth _) (smooth _) (periodic _) (periodic _)
  have hlim : TendstoUniformlyOn
      (fun δ t => realize m (remainder U (R δ).state δ t))
      (fun t => realize m (V t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
    apply remainder_tendstoUniformlyOn m hm hν.le U V (fun n => backgroundDerivative n Y) d g R
    · exact fun t _ => background_divergence Y hY t
    · exact fun t _ => hVd t
    · exact fun n t _ => background_hasDerivAt n Y t
    · exact fun n t _ => hV n t
    · exact background_zero Y
    · exact fun δ _ => (reference_initial hν Y (W 0) v hv a δ).trans hV₀.symm
    · exact fun n δ hδ t _ => scaled_force Y (W 0) a ν hδ t n hY (hW.1 0 (by norm_num))
    · exact fun _ _ _ => sub_add_cancel _ _
    · exact fun n => (source_continuous n _ _ _).continuousOn
    · obtain ⟨D,hD,hbound⟩ := exists_background_derivative_bound Y
      exact ⟨D,hD,fun t ht => hbound t ⟨ht.1,ht.2.le⟩⟩
  constructor
  · have h := hlim.tendsto_at (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    simpa only [remainder_terminal U _ _ (background_one Y),hV₁,map_add,map_smul] using h
  obtain ⟨C,hC,hVc⟩ := exists_realize_bound m V (d m) (fun t _ => hV m t)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / (1+C) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one,
    hsmall,eventually_mem_nhdsWithin] with δ hnear hδ₁ hδ
  change 0 < δ at hδ
  intro t ht
  have hr : t / δ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
  have herr : ‖realize m (remainder U (R δ).state δ (t/δ)) - realize m (V (t/δ))‖ ≤ 1 := by
    rw [← dist_eq_norm,dist_comm]
    exact (hnear _ hr).le
  have hrb : ‖realize m (remainder U (R δ).state δ (t/δ))‖ ≤ 1+C :=
    (norm_le_norm_sub_add _ _).trans (add_le_add herr (hVc _ hr))
  have hb : ‖δ⁻¹ • realize m (U (t/δ))‖ ≤ δ⁻¹*A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
    exact mul_le_mul_of_nonneg_left (hU _ hr) (by positivity)
  have heq := recovery_at_scaled_time U (R δ).state δ (t/δ)
  rw [mul_div_cancel₀ _ hδ.ne'] at heq
  change δ * ‖realize m ((R δ).state t)‖ ≤ _
  rw [← heq,map_add,map_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb hrb)) hδ.le).trans ?_
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
  exact add_le_add le_rfl ((lt_div_iff₀ (by positivity : 0 < 1+C)).mp hδ₁).le

end ControlFoundations.AdjointEvolution
