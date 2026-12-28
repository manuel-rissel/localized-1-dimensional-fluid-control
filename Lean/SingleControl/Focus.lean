module
public import SingleControl.FlatArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Concentrating the nonzero trace near a prescribed point

The norm identities are those of Boundary.DiscSchwarz.
-/
@[expose] public noncomputable section
namespace SingleControl.Chart
open Set Metric Filter Complex
open scoped Topology ContDiff ComplexConjugate

def shift (a x : ℂ) := (x-a) / (1-conj a * x)

private theorem shift_den {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    1-conj a * x ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h : ‖conj a * x‖ < 1 := by
    rw [norm_mul,norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hx) ha
  rw [← he,norm_one] at h
  exact lt_irrefl _ h

private theorem shift_sq (a x : ℂ) :
    ‖1 - conj a * x‖ ^ 2 - ‖x - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,one_re,one_im,
    mul_re,mul_im,conj_re,conj_im]
  ring

private theorem shift_sphere {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ = 1) :
    ‖shift a x‖ = 1 := by
  have he := shift_sq a x
  rw [hx,one_pow,sub_self,mul_zero] at he
  have h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp he)
  rw [shift,norm_div,← h,div_self (norm_ne_zero_iff.mpr (shift_den ha hx.le))]

private theorem shift_ball {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    ‖shift a x‖ < 1 := by
  rw [shift,norm_div,div_lt_one (norm_pos_iff.mpr (shift_den ha hx.le))]
  have h := mul_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg a) ha (by decide : (2:ℕ) ≠ 0)))
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg x) hx (by decide : (2:ℕ) ≠ 0)))
  rw [← shift_sq] at h
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_pos.mp h)

def focus (a : ℂ) (r : ℝ) (x : ℂ) := -shift r (conj a * x)

variable {a x : ℂ} {r : ℝ}

theorem focus_sphere (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ = 1) :
    ‖focus a r x‖ = 1 := by
  rw [focus,norm_neg]
  exact shift_sphere (by simpa [abs_of_pos hr.1] using hr.2) (by rw [norm_mul,norm_conj,ha,hx,one_mul])

theorem focus_interior (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ < 1) :
    ‖focus a r x‖ < 1 := by
  rw [focus,norm_neg]
  exact shift_ball (by simpa [abs_of_pos hr.1] using hr.2) (by rwa [norm_mul,norm_conj,ha,one_mul])

theorem denominator (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ ≤ 1) :
    1-conj (r:ℂ) * (conj a * x) ≠ 0 :=
  shift_den (by simpa [abs_of_pos hr.1] using hr.2) (by rwa [norm_mul,norm_conj,ha,one_mul])

theorem focus_holo (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ ≤ 1) :
    DifferentiableAt ℂ (focus a r) x := by
  unfold focus shift
  fun_prop (disch := exact denominator ha hr hx)

theorem focus_smooth (ha : ‖a‖ = 1) (hr : r ∈ Ioo (0:ℝ) 1) (hx : ‖x‖ ≤ 1) :
    ContDiffAt ℝ ∞ (focus a r) x := by
  suffices h : ContDiffAt ℂ ∞ (focus a r) x from h.restrict_scalars ℝ
  unfold focus shift
  fun_prop (disch := exact denominator ha hr hx)

end SingleControl.Chart
