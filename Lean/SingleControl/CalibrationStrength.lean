module
public import SingleControl.CalibrationDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Calibration of one window and equal-level copies -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

variable {θ C M : ℝ}

variable {A₀ ℓ D φ m x y h : ℝ}

/-- D is the absolute slope, m the half-line mass, φ the central
vorticity profile, x the window integral and y the target integral. -/
def strength (A₀ D m φ x y : ℝ) := D*y/(A₀*m*φ*x)

theorem strength_eq (hℓ : 0 < ℓ) (he : ℓ = A₀*h) (D m φ x y : ℝ) :
    strength A₀ D m φ x y = h*D*y/(ℓ*m*φ*x) := by
  have hh : h ≠ 0 := by intro hz; rw [hz,mul_zero] at he; exact hℓ.ne' he
  rw [he,show A₀*h*m*φ*x = h*(A₀*m*φ*x) by ring, mul_assoc h,
    mul_div_mul_left _ _ hh]
  rfl

theorem strength_copy (A₀ D m φ x y : ℝ) :
    strength A₀ D m (-φ) x (-y) = strength A₀ D m φ x y := by
  simp [strength]

structure Bounds (ℓ r R D m φ x y : ℝ) : Prop where
  width : 0 < ℓ
  lo : 0 < r
  positive : 0 < D
  slope : D ≤ R
  mass : r ≤ m
  central : r ≤ |φ|
  window : r*ℓ ≤ x
  target : |y| ≤ R*ℓ

variable (w : Bounds ℓ r R D m φ x y)
include w

theorem Bounds.denominator : r^3*ℓ^2 ≤ |ℓ*m*φ*x| := by
  have hℓ := w.width
  have hr := w.lo
  have hm := hr.trans_le w.mass
  have hx := (mul_pos hr hℓ).trans_le w.window
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hℓ,abs_of_pos hm,abs_of_pos hx]
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w.mass hℓ.le) w.central hr.le
      (by positivity)) w.window (by positivity) (by positivity))

theorem Bounds.size (ha : 0 < A₀) :
    |strength A₀ D m φ x y| ≤ (R^2/r^3)/A₀ := by
  have hℓ := w.width
  have hr := w.lo
  have hd := w.positive
  have hR := hd.trans_le w.slope
  have hm := hr.trans_le w.mass
  have hx := (mul_pos hr hℓ).trans_le w.window
  rw [strength,abs_div,abs_mul,abs_of_pos hd,abs_mul,abs_mul,abs_mul,abs_of_pos ha,
    abs_of_pos hm,abs_of_pos hx]
  have h₁ := mul_le_mul w.slope w.target (abs_nonneg _) hR.le
  have h₂ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w.mass ha.le)
    w.central hr.le (by positivity)) w.window (by positivity) (by positivity)
  exact (div_le_div₀ (by positivity) h₁ (by positivity) h₂).trans_eq (by field_simp)

theorem Bounds.normalization (ha : 0 < A₀) :
    A₀*(1/D*(strength A₀ D m φ x y*φ*m)) = y/x := by
  have hp := (w.lo.trans_le w.central).ne'
  have hφ := abs_ne_zero.mp hp
  have hm := w.lo.trans_le w.mass
  have hx := (mul_pos w.lo w.width).trans_le w.window
  have hd := w.positive
  unfold strength
  field_simp

theorem Bounds.cancel (ha : 0 < A₀) :
    A₀*(1/D*(strength A₀ D m φ x y*φ*m))*x = y := by
  rw [w.normalization ha,div_mul_cancel₀ _ ((mul_pos w.lo w.width).trans_le w.window).ne']

end SingleControl.Calibration
