module
public import SingleControl.Focus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Invertibility of the disc transformations -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open Set Metric Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {a x : ℂ} {r : ℝ}

theorem focus_closed (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ ≤ 1) :
    ‖focus a r x‖ ≤ 1 :=
  hx.eq_or_lt.elim (fun h => (focus_sphere ha hr h).le) (fun h => (focus_interior ha hr h).le)

def undo (a : ℂ) (r : ℝ) (z : ℂ) := a * focus 1 r z

theorem undo_at (ha : ‖a‖ = 1)
    (h₁ : 1-conj (r:ℂ) * (conj a * x) ≠ 0)
    (h₂ : 1-conj (r:ℂ) * (conj (1:ℂ) * focus a r x) ≠ 0) :
    undo a r (focus a r x) = x := by
  have h : a * conj a = 1 := by rw [Complex.mul_conj',ha]; norm_num
  simp only [map_one,one_mul,conj_ofReal] at h₂
  rw [conj_ofReal] at h₁
  have hf : focus a r x * (1-r*(conj a*x)) = r - conj a*x := by
    rw [focus,shift,conj_ofReal,neg_mul,div_mul_cancel₀ _ h₁,neg_sub]
  unfold undo
  nth_rw 1 [focus]
  rw [shift,map_one,one_mul,conj_ofReal,← neg_div,← mul_div_assoc,div_eq_iff h₂]
  linear_combination -a * hf + x * (1 - r * focus a r x) * h

theorem undo_near (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ ≤ 1) :
    undo a r ∘ focus a r =ᶠ[𝓝 x] id := by
  let den (b z : ℂ) := 1-conj (r:ℂ) * (conj b * z)
  have hd (b) : Continuous (den b) := by unfold den; fun_prop
  have h₁ : den a x ≠ 0 := denominator ha hr hx
  have h₂ : den 1 (focus a r x) ≠ 0 := denominator norm_one hr (focus_closed ha hr hx)
  filter_upwards [(hd a).continuousAt.eventually_ne h₁, ((hd 1).continuousAt.comp
    (focus_smooth ha hr hx).continuousAt).eventually_ne h₂] with y hy hz
  exact undo_at ha hy hz

theorem focus_injective (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    InjOn (focus a r) (closedBall 0 1) := by
  apply LeftInvOn.injOn (f₁' := undo a r)
  intro x hx
  exact (undo_near ha hr (mem_closedBall_zero_iff.mp hx)).self_of_nhds

theorem focus_regular (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ ≤ 1) :
    Function.Injective (fderiv ℝ (focus a r) x) := by
  have hu : ContDiffAt ℝ ∞ (undo a r) (focus a r x) :=
    contDiffAt_const.mul (focus_smooth norm_one hr (focus_closed ha hr hx))
  have he := (undo_near ha hr hx).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hu.differentiableAt (by simp))
    ((focus_smooth ha hr hx).differentiableAt (by simp)),fderiv_id] at he
  exact Function.LeftInverse.injective
    (f := fderiv ℝ (focus a r) x) (g := fderiv ℝ (undo a r) (focus a r x))
    fun v => DFunLike.congr_fun he v

end SingleControl.Chart
