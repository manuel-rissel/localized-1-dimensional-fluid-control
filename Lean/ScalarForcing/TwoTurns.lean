module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Geometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Selecting a radius and an angle with two fixed centers

The two centers are p and its rotation through exactly 1/100 radians.
The distance between them is less than a/100, and twice that distance
is greater than a/100. The first arc therefore supplies any radius
below a/100. The second arc selects its azimuth.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing
open Geometry Set

/-- The normalized center separation is 2 sin(1/200). -/
theorem chord_bounds :
    1/200 < ‖(Circle.exp (1/100) : ℂ)-1‖ ∧ ‖(Circle.exp (1/100) : ℂ)-1‖ < 1/100 := by
  have hl := Real.sin_gt_sub_cube (show (0:ℝ)<1/100/2 by norm_num)
  have hu := Real.sin_lt (show (0:ℝ)<1/100/2 by norm_num)
  rw [Circle.coe_exp,mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  constructor <;> linarith

theorem fixed_chord {a : ℝ} (ha : 0 < a) {p q : ℂ} (hp : ‖p‖ = a)
    (hq : q = (Circle.exp (1/100) : ℂ) * p) :
    a/100 < 2 * ‖q-p‖ ∧ 2 * ‖q-p‖ < a/50 := by
  rw [hq,← sub_one_mul,norm_mul,hp]
  constructor
  · linarith [mul_lt_mul_of_pos_right chord_bounds.1 ha]
  · linarith [mul_lt_mul_of_pos_right chord_bounds.2 ha]

theorem select_radius {p q : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ 2 * ‖q-p‖) :
    ∃ κ ∈ Icc (0:ℝ) Real.pi, ‖turn q (Circle.exp κ) p-p‖ = r := by
  let f := fun t : ℝ => ‖turn q (Circle.exp t) p-p‖
  have hf : Continuous f := by
    unfold f turn
    exact ((continuous_const.add
      ((continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const)).sub
        continuous_const).norm
  have h₀ : f 0 = 0 := by simp [f]
  have hπ : f Real.pi = 2*‖q-p‖ := by
    have he : turn q (Circle.exp Real.pi) p-p = 2*(q-p) := by
      simp only [turn, Circle.coe_exp, Complex.exp_pi_mul_I]
      ring
    unfold f
    rw [he,norm_mul]
    norm_num
  apply intermediate_value_Icc Real.pi_pos.le hf.continuousOn
  rw [h₀,hπ]
  exact ⟨hr,h⟩

end ControlFoundations.ScalarForcing
