module

public import SingleControl.PulseResidualFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration of the slot flux inequalities
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Flux
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω : Set Plane} {ρ C e B M : ℝ}

def times (e ρ : ℝ) := Icc (e-ρ^2) e

lemma duration (e ρ : ℝ) : volume.real (times e ρ) = ρ^2 := by
  rw [times,volume_real_Icc,sub_sub_cancel,max_eq_left (sq_nonneg _)]

lemma finite_duration (e ρ : ℝ) : IsFiniteMeasure (volume.restrict (times e ρ)) :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne

section
variable {V : Type*} [NormedAddCommGroup V] {F : ℝ → V} {Q : ℝ → ℝ}
local notation "μ" => volume.restrict (times e ρ)

theorem squared_bound (hB : 0 ≤ B) (hm : AEStronglyMeasurable F μ)
    (hi : Integrable Q μ) (hn : ∀ t ∈ times e ρ, 0 ≤ Q t)
    (he : ∀ᵐ t ∂μ, ‖F t‖ ≤ B*√(Q t)) :
    MemLp F 2 μ ∧ √(∫ t, ‖F t‖^2 ∂μ) ≤ B*√(∫ t, Q t ∂μ) := by
  have h : ∀ᵐ t ∂μ, ‖F t‖^2 ≤ B^2*Q t := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq
      (by rw [mul_pow,sq_sqrt (hn t ht')])
  have hg := hi.const_mul (B^2)
  have hf : Integrable (fun t => ‖F t‖^2) μ := by
    refine hg.mono' (hm.norm.pow 2) ?_
    filter_upwards [h] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hf,
    (sqrt_le_sqrt (integral_mono_ae hf hg h)).trans_eq ?_⟩
  rw [integral_const_mul,sqrt_mul (sq_nonneg _),sqrt_sq hB]

theorem first_bound (hρ : 0 < ρ) (hf : MemLp F 2 μ)
    (he : √(∫ t, ‖F t‖^2 ∂μ) ≤ B) :
    (∫ t, ‖F t‖ ∂μ) ≤ ρ * B := by
  have := finite_duration e ρ
  have h := cauchy_abs (memLp_const (p := 2) (1:ℝ)) hf.norm
  simp only [abs_one,abs_norm,one_mul,one_pow,setIntegral_const,
    smul_eq_mul,mul_one,duration,sqrt_sq hρ.le] at h
  exact h.trans (mul_le_mul_of_nonneg_left he hρ.le)

theorem small_time (hρ : 0 < ρ) (hB : 0 ≤ B) (hm : AEStronglyMeasurable F μ)
    (he : ∀ᵐ t ∂μ, ‖F t‖ ≤ B) :
    MemLp F 2 μ ∧ √(∫ t, ‖F t‖^2 ∂μ) ≤ B*ρ ∧ (∫ t, ‖F t‖ ∂μ) ≤ ρ*(B*ρ) := by
  have := finite_duration e ρ
  obtain ⟨hf,h⟩ := squared_bound hB hm (integrable_const (1:ℝ))
    (fun _ _ => zero_le_one) (by simpa using he)
  rw [setIntegral_const,smul_eq_mul,mul_one,duration,sqrt_sq hρ.le] at h
  exact ⟨hf,h,first_bound hρ hf h⟩

end

variable {V : Type*} [NormedAddCommGroup V] {F G : ℝ → V}

theorem sum_first (hF : IntegrableOn F (times e ρ)) (hG : IntegrableOn G (times e ρ)) :
    (∫ t in times e ρ, ‖F t+G t‖) ≤
      (∫ t in times e ρ, ‖F t‖) + (∫ t in times e ρ, ‖G t‖) := by
  rw [← integral_add hF.norm hG.norm]
  exact integral_mono (hF.add hG).norm (hF.norm.add hG.norm) (fun _ => norm_add_le _ _)

end SingleControl.Pulse.Cartesian.Flux
