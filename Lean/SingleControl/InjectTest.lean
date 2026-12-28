module
public import SingleControl.InjectPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Heat packet mass tested against a smooth boundary layer -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


theorem heat_identity (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hp : WallPath 1 S 0 P G (fun t x => a t*u x)) (h₀ : P 0 = 0)
    (hu : EqOn u ψ (frontier Ω)) (hs : 0 ≤ S)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hw : ∀ x ∈ frontier Ω, f x = 0)
    {D : H Ω} (hx : ⇑x =ᵐ[volume.restrict Ω] f)
    (hy : ⇑D =ᵐ[volume.restrict Ω] gradient f)
    (hz : ⇑y =ᵐ[volume.restrict Ω] divergence (gradient f)) :
    ⟪x,P S⟫_ℝ + (∫ s in (0:ℝ)..S, a s) * wallIntegral Ω ψ (gradient f) =
      ∫ s in (0:ℝ)..S, ⟪y,P s⟫_ℝ := by
  have he := hp.equation.graph (smooth_graph dom hf hw hx hy) (right_mem_Icc.mpr hs)
  have hG : IntervalIntegrable G volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
      (hp.dissipation.integrable (by norm_num))
  have hi := (innerSL ℝ D).intervalIntegral_comp_comm hG
  have hg : ContinuousOn (fun t => ⟪y,P t⟫_ℝ) (Icc 0 S) := continuousOn_const.inner hp.continuous
  have ht : IntervalIntegrable (fun t => ⟪y,P t⟫_ℝ) volume 0 S :=
    hg.intervalIntegrable_of_Icc hs
  simp only [Pi.zero_apply,zero_apply,one_smul,zero_sub,h₀,sub_zero,
    intervalIntegral.integral_neg,inner_neg_right] at he
  simp only [innerSL_apply_apply] at hi
  rw [he,← hi,neg_add_eq_sub,sub_eq_iff_eq_add',← intervalIntegral.integral_mul_const]
  have hg' : IntervalIntegrable (fun t => ⟪D,G t⟫_ℝ) volume 0 S :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hG).const_inner D)
  rw [← intervalIntegral.integral_add hg' ht]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hs]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp.gradient]
    with t h
  have h₁ := trace_pair dom h (smooth_gradient hf) (compact_gradient hk) hy hz
  exact (h₁.trans (wall_trace dom h.1 hψ (smooth_gradient hf) (compact_gradient hk)
    (C := a t) (fun z hz => congrArg (a t * ·) (hu hz)))).symm

theorem test_error (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hp : WallPath 1 (r^2) 0 P G (fun t x => a t*u x)) (h₀ : P 0 = 0)
    (hu : EqOn u ψ (frontier Ω)) (hr : 0 < r)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hw : ∀ x ∈ frontier Ω, f x = 0)
    (hx : ⇑x =ᵐ[volume.restrict Ω] f)
    (hy : ⇑y =ᵐ[volume.restrict Ω] divergence (gradient f))
    (he : ∀ t ∈ Icc 0 (r^2), ‖P t‖^2 ≤ M/r) :
    (⟪x,P (r^2)⟫_ℝ + (∫ s in (0:ℝ)..(r^2), a s) * wallIntegral Ω ψ (gradient f))^2 ≤
      ‖y‖^2 * M * r^3 := by
  let g := continuous_mem dom (continuous_gradient hf)
  rw [heat_identity dom hψ hp h₀ hu (sq_nonneg _) hf hk hw hx g.coeFn_toLp hy]
  have h : ‖∫ t in (0:ℝ)..(r^2), ⟪y,P t⟫_ℝ‖ ≤
      (‖y‖*Real.sqrt (M/r))*|r^2-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le (sq_nonneg _)]
    intro t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (he t (Ioc_subset_Icc_self ht))) (norm_nonneg _))
  have hm : 0 ≤ M/r := (sq_nonneg _).trans (he _ (right_mem_Icc.mpr (sq_nonneg _)))
  rw [sub_zero,abs_of_nonneg (sq_nonneg _)] at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt hm] at h'
  exact h'.trans_eq (by field_simp)

end SingleControl.Injection
