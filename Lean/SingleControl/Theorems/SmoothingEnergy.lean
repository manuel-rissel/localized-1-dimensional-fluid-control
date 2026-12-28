module
public import SingleControl.Theorems.SmoothingRestart
import Mathlib.Tactic.Positivity

/-! # Uniform exponential cost for forces and initial states in bounded sets -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Smoothing
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {ν K T B D C L E R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem velocity_ball (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (a : EnergyVelocity Ω ν T x F) (hf : MemLp F 2 τ) (hx : ‖x‖^2 ≤ E) (hr : cost F 0 T ≤ R) :
    (∫ t in Icc 0 T, ‖a.w t‖^2) ≤
    ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 *
      ((E + ν⁻¹ * Reset.curlConstant dom ^ 2 * R)/ν) := by
  let H := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have he : (∫ t in Icc 0 T, ‖curl Ω (a.w t)‖^2) ≤
      (E + ν⁻¹ * Reset.curlConstant dom ^ 2 * R)/ν := by
    rw [le_div_iff₀ hν,mul_comm]
    exact (kinetic_bound dom hν hT hf a).trans (add_le_add hx
      (mul_le_mul_of_nonneg_left hr (by positivity)))
  have hi : Integrable (fun t => ‖curl Ω (a.w t)‖^2) τ :=
    (a.energy.continuousLinearMap_comp (curl Ω)).integrable_norm_pow (by norm_num)
  refine le_trans (integral_mono_ae (a.energy.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
    (hi.const_mul (‖H‖^2)) (Eventually.of_forall fun t => ?_)) ?_
  · have h := H.le_opNorm (curl Ω (a.w t))
    change ‖reconstruction dom.curl_bijective (curl Ω (a.w t))‖ ≤ _ at h
    rw [reconstruction_curl] at h
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- A single Gronwall factor works for every reference solution with the
same energy bounds, and for every earlier observation time. -/
theorem exponent (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (K E R : ℝ) :
    ∃ L ≥ 0, ∀ {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ → ‖x‖^2 ≤ E → cost F 0 T ≤ R →
      ∀ a : EnergyVelocity Ω ν T x F, ∀ t ∈ Icc 0 T,
        Real.exp (∫ r in (0:ℝ)..t, 1 + (4*K^2/ν)*‖a.w r‖^2) ≤ L := by
  let D := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 *
      ((E + ν⁻¹ * Reset.curlConstant dom ^ 2 * R)/ν)
  let P := 4*K^2/ν
  have hp : 0 ≤ P := by unfold P; positivity
  refine ⟨Real.exp (T + P*D),(Real.exp_pos _).le,?_⟩
  intro x F hf hx hr a t ht
  rw [Real.exp_le_exp,intervalIntegral.integral_of_le ht.1]
  have h₁ : Integrable (fun _ => (1:ℝ)) τ := integrable_const _
  have h₂ : Integrable (fun r => ‖a.w r‖^2) τ := a.energy.integrable_norm_pow (by norm_num)
  have hi := h₁.add (h₂.const_mul P)
  refine (integral_mono_measure (Measure.restrict_mono_set _
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    (Eventually.of_forall fun _ => add_nonneg zero_le_one (mul_nonneg hp (sq_nonneg _))) hi).trans ?_
  rw [integral_add h₁ (h₂.const_mul P),setIntegral_const,Real.volume_real_Icc,sub_zero,
    max_eq_left hT.le,smul_eq_mul,mul_one,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (velocity_ball dom hν hT a hf hx hr) hp)

end SingleControl.Theorems.Smoothing
