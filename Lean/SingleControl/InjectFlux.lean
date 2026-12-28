module
public import SingleControl.InjectOutward
public import Boundary.WallValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Strict positivity of the wall pairing of a nonnegative, nonzero trace -/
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


theorem wall_lower (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∃ C : ℝ, 0 ≤ wallIntegral Ω ψ V + C * flux Ω ψ f := by
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hv.continuous.continuousOn
  refine ⟨C,?_⟩
  have hu : ContDiff ℝ ∞ (ψ • V) := hψ.smul hv
  have hw : ContDiff ℝ ∞ (ψ • gradient f) := hψ.smul (smooth_gradient hf.smooth)
  rw [flux,wall_div Ω hψ hv,wall_div Ω hψ (smooth_gradient hf.smooth),← div_mix dom hu hw]
  refine outward dom hf (hu.add (contDiff_const.smul hw))
    ((hk.smul_left (f := ψ)).add (((compact_gradient hf.compact).smul_left (f := ψ)).comp_left
      (g := fun v => C • v) (smul_zero _))) ?_
  intro x hx
  change 0 ≤ ⟪ψ x • V x + C • ψ x • gradient f x,gradient f x⟫_ℝ
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hf.normal x hx,one_pow,mul_one,mul_comm C,← mul_add]
  apply mul_nonneg (hn x hx)
  have hb := abs_real_inner_le_norm (V x) (gradient f x)
  rw [hf.normal x hx,mul_one] at hb
  exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans (hb.trans (hC x hx.1)))

theorem wall_vanish (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hz : flux Ω ψ f = 0) (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    wallIntegral Ω ψ V = 0 := by
  obtain ⟨_,h⟩ := wall_lower dom hf hψ hn hv hk
  obtain ⟨_,h'⟩ := wall_lower dom hf hψ hn (V := -V) hv.neg hk.neg
  have he : wallIntegral Ω ψ (-V) = -(wallIntegral Ω ψ V) := by
    rw [wall_div Ω hψ (V := -V) hv.neg,wall_div Ω hψ hv,smul_neg,← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [divergence,fderiv_neg]
  rw [hz,mul_zero,add_zero] at h
  rw [he,hz,mul_zero,add_zero] at h'
  exact le_antisymm (neg_nonneg.mp h') h

theorem flux_pos (dom : Domain Ω Γ) (hf : Depth Ω f)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hm : ∃ x ∈ frontier Ω, ψ x ≠ 0) : 0 < flux Ω ψ f := by
  have hp : 0 ≤ flux Ω ψ f := by
    rw [flux,wall_div Ω hψ (smooth_gradient hf.smooth)]
    apply outward dom hf (hψ.smul (smooth_gradient hf.smooth))
      ((compact_gradient hf.compact).smul_left (f := ψ))
    intro x hx
    change 0 ≤ ⟪ψ x • gradient f x,gradient f x⟫_ℝ
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hf.normal x hx,one_pow,mul_one]
    exact hn x hx
  refine lt_of_le_of_ne hp fun h => ?_
  let p := continuous_mem dom hψ.continuous
  let g := continuous_mem dom (continuous_gradient hψ)
  have ht : ZeroTraceGradient (p.toLp ψ) (g.toLp (gradient ψ)) := by
    intro V hv hk
    have ha := wall_vanish dom hf hψ hn h.symm hv hk
    rw [wallIntegral,integral_add,add_eq_zero_iff_eq_neg] at ha
    · refine Eq.trans (integral_congr_ae ?_) (ha.trans (congrArg Neg.neg (integral_congr_ae ?_)))
      · filter_upwards [g.coeFn_toLp] with x hx
        rw [hx]
      · filter_upwards [p.coeFn_toLp] with x hx
        rw [hx]
    · exact ((continuous_mem dom hv.continuous).norm.integrable_mul g.norm).mono'
        (hv.continuous.inner (continuous_gradient hψ)).aestronglyMeasurable
        (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
    · exact p.integrable_mul (continuous_mem dom (divergence_smooth hv).continuous)
  obtain ⟨x,hx,hh⟩ := hm
  exact hh (dom.wall_value ht hψ p.coeFn_toLp g.coeFn_toLp x hx)

end SingleControl.Injection
