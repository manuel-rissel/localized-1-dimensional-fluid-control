module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.TransportAvailability

/-!
# A uniform stability bound along a singular return

The extracted remainder is uniformly bounded in any prescribed
Sobolev norm. Recovering the physical state adds a term of order
δ⁻¹, so the product of the interval length and its norm stays bounded.
This is the quantity needed for stability of the return.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TransportHigh

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open CoreTransportSobolev PhysicalQuadratic PhysicalPhaseSpace
open PhysicalHydrodynamicRemainder PhysicalHydrodynamicConvergence
open TwoPulse InjectedReturn TransportAvailability
open scoped Topology

/-- A bound on the full nonlinear reference solution uniform after
multiplication by its duration, including the large velocity excursion. -/
theorem uniform_leading_bound {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 2 ≤ m)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : SmoothField, ∀ hv : v ∈ solenoidalFields, ∀ amp : ℝ,
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ M : ℝ, 0 ≤ M ∧ M*δ ≤ B ∧
      ∀ t ∈ Icc 0 δ, ‖realize m ((reference hν Y (W 0) v hv amp δ).state t)‖ ≤ M := by
  let K := correction ν Y
  let U := background Y
  obtain ⟨A,hA,hU⟩ := exists_realize_bound m U (backgroundDerivative m Y)
    (fun t _ => background_hasDerivAt m Y t)
  refine ⟨A + 1, by positivity, ?_⟩
  intro v hv amp
  let V := state Y v K hY W amp
  let ref := reference hν Y (W 0) v hv amp
  have hK : K ∈ solenoidalFields := correction_solenoidal ν Y hY
  have hstart := state_initial Y v K hY W amp hv
  have hZ := hWd 0 (by norm_num)
  have hd := fun n => state_hasDerivAt n Y v K hY W amp hv
    (correction_kernel ν Y n (hkernel n)) (hW n)
  have hlim : TendstoUniformlyOn
      (fun δ t => realize m (remainder U (ref δ).state δ t))
      (fun t => realize m (V t)) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
    apply remainder_tendstoUniformlyOn m hm hν.le U V
      (fun n => backgroundDerivative n Y) (fun n => stateDerivative n Y v K hY W amp)
      (fun n => source n K W amp) ref
    · exact fun t _ => background_divergence Y hY t
    · exact fun t _ => state_divergence Y v K hY W amp hK hWd t
    · exact fun n t _ => background_hasDerivAt n Y t
    · exact fun n t _ => hd n t
    · exact background_zero Y
    · intro δ _
      exact (reference_initial hν Y (W 0) v hv amp δ).trans hstart.symm
    · intro n δ hδ t _
      exact scaled_force Y (W 0) amp ν hδ t n hY hZ (hstat n)
    · exact fun n t _ => state_equation n Y v K hY W amp t
    · exact fun n => (source_continuous n K W amp).continuousOn
    · obtain ⟨B,hB,hbound⟩ := exists_background_derivative_bound Y
      exact ⟨B,hB,fun t ht => hbound t ⟨ht.1,ht.2.le⟩⟩
  obtain ⟨C,hC,hV⟩ := exists_realize_bound m V (stateDerivative m Y v K hY W amp)
    (fun t _ => hd m t)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / (1+C) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one,
    hsmall,eventually_mem_nhdsWithin] with δ hnear hδ₁ hδ
  change 0 < δ at hδ
  refine ⟨δ⁻¹*A + (1+C),by positivity,?_,?_⟩
  · rw [add_mul,mul_right_comm δ⁻¹,inv_mul_cancel₀ hδ.ne',one_mul]
    exact add_le_add le_rfl ((lt_div_iff₀' (by positivity : 0 < 1+C)).mp hδ₁).le
  intro t ht
  have hr : t / δ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
  have herr : ‖realize m (remainder U (ref δ).state δ (t/δ)) - realize m (V (t/δ))‖ ≤ 1 := by
    rw [← dist_eq_norm,dist_comm]
    exact (hnear _ hr).le
  have hrb : ‖realize m (remainder U (ref δ).state δ (t/δ))‖ ≤ 1+C :=
    (norm_le_norm_sub_add _ _).trans (add_le_add herr (hV _ hr))
  have hb : ‖δ⁻¹ • realize m (U (t/δ))‖ ≤ δ⁻¹*A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
    exact mul_le_mul_of_nonneg_left (hU _ hr) (by positivity)
  have heq := recovery_at_scaled_time U (ref δ).state δ (t/δ)
  rw [mul_div_cancel₀ _ hδ.ne'] at heq
  change ‖realize m ((ref δ).state t)‖ ≤ _
  rw [← heq,map_add,map_smul]
  exact (norm_add_le _ _).trans (add_le_add hb hrb)

/-- The weighted bound specialized to one reference. -/
theorem bounded {ν : ℝ} (hν : 0 < ν) (m : ℕ) (hm : 2 ≤ m)
    (Y : SmoothField) (W : ℝ → SmoothField)
    (hY : Y ∈ solenoidalFields)
    (hstat : ∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0)
    (hkernel : ∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
      (smooth _) (smooth _) (periodic _) (periodic _) = 0)
    (hWd : ∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields)
    (hW : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => realize n (W t))
        (-projectedMixed n Y (W s) (smooth _) (smooth _) (periodic _) (periodic _)) s)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (amp : ℝ) :
    ∃ B : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ M : ℝ, 0 ≤ M ∧ M*δ ≤ B ∧
      ∀ t ∈ Icc 0 δ, ‖realize m ((reference hν Y (W 0) v hv amp δ).state t)‖ ≤ M := by
  obtain ⟨B,_,hb⟩ := uniform_leading_bound hν m hm Y W hY hstat hkernel hWd hW
  exact ⟨B,hb v hv amp⟩

end ControlFoundations.TransportHigh
