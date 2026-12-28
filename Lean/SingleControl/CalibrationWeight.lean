module
public import SingleControl.CalibrationTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # First normal moments with selective survival -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

variable {θ C M : ℝ}

variable {U V D : ℝ → ℝ} {k : ℝ}

/-- Actual normalized amplitude U and its separated half-line model V. -/
structure Column (θ C : ℝ) (U V : ℝ → ℝ) : Prop where
  cut : θ ∈ Ioc (0:ℝ) 1
  nn : 0 ≤ C
  measured : Measurable U
  ideal : Measurable V
  decay : ∀ z > 0, |U z| ≤ C*exp (-z)
  decay' : ∀ z > 0, |V z| ≤ C*exp (-z)
  close : ∀ z ∈ Icc θ (1/θ), |U z - V z| ≤ C*θ^2

/-- D includes the Jacobian, the survival indicator and the new depth
in units of one wavelength. On unselected branches k is zero. -/
structure Weight (θ M k : ℝ) (V D : ℝ → ℝ) : Prop where
  nn : 0 ≤ M
  measured : Measurable D
  kept : |k| ≤ M
  growth : ∀ z > 0, |D z| ≤ M*(1+z)
  bounded : ∀ z ∈ Ioc 0 (1/θ), |D z| ≤ M
  height : ∀ z ∈ Icc θ (1/θ), V z ≠ 0 → |D z-k| ≤ M*θ

variable (h : Column θ C U V) (w : Weight θ M k V D)
include h w

theorem Column.low (hz : z ∈ Ioc 0 θ) :
    |D z * U z - k * V z| ≤ 32*M*C*gauge θ z := by
  have hθ := h.cut.1
  have hM := w.nn
  have hC := h.nn
  have hz' : z ∈ Ioc 0 (1/θ) := ⟨hz.1,hz.2.trans (h.cut.2.trans
    (one_le_div hθ |>.mpr h.cut.2))⟩
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hz.1.le)
  have he' := mul_le_of_le_one_right hC he
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (w.bounded z hz') ((h.decay z hz.1).trans he')
    (abs_nonneg _) hM) (mul_le_mul w.kept ((h.decay' z hz.1).trans he')
    (abs_nonneg _) hM)).trans ?_
  exact (show M*C + M*C ≤ 32*M*C by nlinarith [mul_nonneg hM hC]).trans
    (le_mul_of_one_le_right (by positivity) (gauge_low hθ hz))

theorem Column.middle (hz : z ∈ Icc θ (1/θ)) :
    |D z * U z - k * V z| ≤ 32*M*C*gauge θ z := by
  have hθ := h.cut.1
  have hM := w.nn
  have hC := h.nn
  have hz' : z ∈ Ioc 0 (1/θ) := ⟨hθ.trans_le hz.1,hz.2⟩
  have h₀ : |(D z - k)*V z| ≤ M*θ*(C*tail z) := by
    by_cases hv : V z = 0
    · rw [hv,mul_zero,abs_zero]
      have := tail_pos z
      positivity
    rw [abs_mul]
    exact mul_le_mul (w.height z hz hv)
      ((h.decay' z hz'.1).trans (mul_le_mul_of_nonneg_left (slow hz'.1.le) hC))
      (abs_nonneg _) (by positivity)
  rw [show D z * U z - k * V z = D z * (U z - V z) + (D z - k)*V z by ring]
  refine (abs_add_le _ _).trans ((add_le_add (b := M*(C*θ^2)) ?_ h₀).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (w.bounded z hz') (h.close z hz) (abs_nonneg _) hM
  · have hp : 0 ≤ θ^2 + θ*tail z := by have := tail_pos z; positivity
    rw [show M*(C*θ^2)+ M*θ*(C*tail z) = M*C*(θ^2 + θ*tail z) by ring]
    exact mul_le_mul (by nlinarith [mul_nonneg hM hC]) (gauge_mid hz') hp (by positivity)

theorem Column.high (hz : 1/θ < z) :
    |D z * U z - k * V z| ≤ 32*M*C*gauge θ z := by
  have hθ := h.cut.1
  have hM := w.nn
  have hC := h.nn
  have hz' : 0 < z := lt_trans (by positivity) hz
  have hv : 1 ≤ θ*(1+z) := by linarith [(div_lt_iff₀ hθ).mp hz]
  have hh : (1+z)*exp (-z) ≤ θ*(16*tail z) :=
    le_trans (le_mul_of_one_le_left (by positivity) hv) (by
      rw [show θ*(1+z)*((1+z)*exp (-z)) = θ*((1+z)^2*exp (-z)) by ring]
      exact mul_le_mul_of_nonneg_left (fast hz'.le) hθ.le)
  have hk := w.kept.trans (le_mul_of_one_le_right hM (le_add_of_nonneg_right hz'.le))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (w.growth z hz') (h.decay z hz') (abs_nonneg _)
    (by positivity)) (mul_le_mul hk (h.decay' z hz') (abs_nonneg _) (by positivity))).trans ?_
  have hr := mul_le_mul_of_nonneg_left hh (show 0 ≤ M*C by positivity)
  have hs := mul_le_mul_of_nonneg_left (gauge_high θ z) (show 0 ≤ 32*M*C by positivity)
  linarith only [hr,hs]

theorem Column.bound (hz : 0 < z) :
    |D z * U z - k * V z| ≤ 32*M*C*gauge θ z := by
  rcases le_or_gt z θ with hl|hl
  · exact h.low w ⟨hz,hl⟩
  rcases le_or_gt z (1/θ) with hr|hr
  · exact h.middle w ⟨hl.le,hr⟩
  exact h.high w hr

theorem Column.difference_integrable :
    IntegrableOn (fun z => D z * U z - k * V z) (Ioi (0:ℝ)) := by
  refine ((gauge_integrable θ).const_mul (32*M*C)).mono'
    (((w.measured.mul h.measured).sub (measurable_const.mul h.ideal)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using h.bound w hz.out

omit w in
theorem Column.model_integrable : IntegrableOn V (Ioi (0:ℝ)) := by
  refine ((integrableOn_exp_neg_Ioi 0).const_mul C).mono' h.ideal.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using h.decay' z hz.out

theorem Column.weighted_integrable :
    IntegrableOn (fun z => D z * U z) (Ioi (0:ℝ)) := by
  have h' := (h.difference_integrable w).add (h.model_integrable.const_mul k)
  simpa only [Pi.add_def,sub_add_cancel] using h'

theorem Column.weighted :
    |(∫ z in Ioi (0:ℝ), D z * U z) - k * ∫ z in Ioi (0:ℝ), V z| ≤ 128*M*C*θ := by
  rw [← integral_const_mul,← integral_sub (h.weighted_integrable w)
    (h.model_integrable.const_mul _),← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le ((gauge_integrable θ).const_mul (32*M*C)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using h.bound w hz.out
  rw [integral_const_mul,gauge_total h.cut.1]
  ring_nf
  exact le_rfl

end SingleControl.Calibration
