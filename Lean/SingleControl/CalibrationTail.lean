module
public import SingleControl.CalibrationScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # An integrable error bound in rescaled depth -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

variable {θ C M : ℝ}

def tail (z : ℝ) := exp (-(1/2)*z)

theorem tail_pos (z : ℝ) : 0 < tail z := exp_pos _

theorem tail_integrable : IntegrableOn tail (Ioi (0:ℝ)) :=
  integrableOn_exp_mul_Ioi (by norm_num) 0

theorem tail_total : (∫ z in Ioi (0:ℝ), tail z) = 2 := by
  unfold tail
  rw [integral_exp_mul_Ioi (by norm_num)]
  norm_num

theorem slow (hz : 0 ≤ z) : exp (-z) ≤ tail z := by
  apply exp_le_exp.mpr
  linarith

theorem fast (hz : 0 ≤ z) : (1+z)^2*exp (-z) ≤ 16*tail z := by
  have h : 1+z ≤ 4*exp (z/4) := by linarith [add_one_le_exp (z/4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
    (exp_pos _).le).trans_eq ?_
  unfold tail
  rw [mul_pow,← exp_nat_mul, mul_assoc,← exp_add]
  congr 2 <;> norm_num
  ring

def block (t c z : ℝ) := (Ioc (0:ℝ) t).indicator (fun _ => c) z

theorem block_nonneg (t : ℝ) (hC : 0 ≤ C) (z : ℝ) : 0 ≤ block t C z :=
  indicator_nonneg (fun _ _ => hC) _

theorem block_integrable (t c : ℝ) : IntegrableOn (block t c) (Ioi (0:ℝ)) := by
  exact ((integrableOn_const (s := Ioc 0 t) (μ := volume) (by simp) (C := c)).integrable_indicator
    measurableSet_Ioc).integrableOn

theorem block_total (ht : 0 ≤ t) (c : ℝ) : (∫ z in Ioi (0:ℝ), block t c z) = t*c := by
  unfold block
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    setIntegral_const,Real.volume_real_Ioc_of_le ht,sub_zero,smul_eq_mul]

def gauge (θ z : ℝ) := block θ 1 z + block (1/θ) (θ^2) z + θ*tail z

theorem gauge_integrable (θ : ℝ) : IntegrableOn (gauge θ) (Ioi (0:ℝ)) :=
  ((block_integrable _ _).add (block_integrable _ _)).add (tail_integrable.const_mul _)

theorem gauge_total (ht : 0 < θ) : (∫ z in Ioi (0:ℝ), gauge θ z) = 4*θ := by
  unfold gauge
  rw [integral_add (f := fun z => block θ 1 z + block (1/θ) (θ^2) z)
    ((block_integrable _ _).add (block_integrable _ _))
    (tail_integrable.const_mul _),integral_add (block_integrable _ _) (block_integrable _ _),
    block_total ht.le,block_total (by positivity),integral_const_mul,tail_total]
  field_simp
  ring

theorem gauge_low (hθ : 0 < θ) (hz : z ∈ Ioc 0 θ) : 1 ≤ gauge θ z := by
  have h := block_nonneg (1/θ) (sq_nonneg θ) z
  have h₀ : block θ 1 z = 1 := indicator_of_mem hz _
  rw [gauge,h₀]
  linarith [mul_pos hθ (tail_pos z)]

theorem gauge_mid (hz : z ∈ Ioc 0 (1/θ)) :
    θ^2 + θ*tail z ≤ gauge θ z := by
  have h₀ : block (1/θ) (θ^2) z = θ^2 := indicator_of_mem hz _
  rw [gauge,h₀]
  linarith [block_nonneg θ zero_le_one z]

theorem gauge_high (θ z : ℝ) : θ*tail z ≤ gauge θ z := by
  unfold gauge
  linarith [block_nonneg θ zero_le_one z,block_nonneg (1/θ) (sq_nonneg θ) z]

end SingleControl.Calibration
