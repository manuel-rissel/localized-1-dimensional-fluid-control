module
public import SingleControl.CalibrationTiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Normalization across the signed copies -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

variable {θ C M : ℝ}

variable {A₀ ℓ D φ m x y h : ℝ}

variable (w : Bounds ℓ r R D m φ x y)
include w

theorem Bounds.normalized_atom (ha : 0 < A₀) (D' χ : ℝ) :
    A₀*(1/D*(strength A₀ D m φ x y * D' * χ * m)) = (y/x)*χ*(D'/φ) := by
  have hφ := abs_ne_zero.mp (w.lo.trans_le w.central).ne'
  rw [← w.normalization ha]
  field_simp

theorem Bounds.ratio : |y/x| ≤ R/r := by
  have hℓ := w.width
  have hr := w.lo
  have hR := w.positive.trans_le w.slope
  have hx := (mul_pos hr hℓ).trans_le w.window
  rw [abs_div,abs_of_pos hx]
  exact (div_le_div₀ (by positivity) w.target (by positivity) w.window).trans_eq
    (by field_simp)

theorem Bounds.atom_diff (ha : 0 < A₀) {φ' χ : ℝ} (hχ : |χ| ≤ R) (hφ : |φ'-φ| ≤ R*ℓ) :
    |A₀*(1/D*(strength A₀ D m φ x y * φ' * χ * m)) - (y/x)*χ| ≤
      (R/r)*R*(R/r)*ℓ := by
  have hφ' := abs_ne_zero.mp (w.lo.trans_le w.central).ne'
  have hℓ := w.width
  have hr := w.lo
  have hR := w.positive.trans_le w.slope
  rw [w.normalized_atom ha,← mul_sub_one,div_sub_one hφ',abs_mul,abs_mul,abs_div (φ'-φ) φ,
    mul_assoc ((R/r)*R),div_mul_eq_mul_div R r ℓ]
  exact mul_le_mul (mul_le_mul w.ratio hχ (abs_nonneg _) (by positivity))
    (div_le_div₀ (by positivity) hφ hr w.central) (by positivity) (by positivity)

end SingleControl.Calibration
