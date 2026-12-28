module
public import SingleControl.PushError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Calibrating repeated forward and reverse passages -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

def width (t : ℝ) (n : ℕ) := (t / gain / n) ^ (3:ℝ)⁻¹

theorem width_pos {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) : 0 < width t n :=
  Real.rpow_pos_of_pos (div_pos (div_pos ht gain_pos) (by positivity)) _

theorem width_zero (t : ℝ) : Tendsto (width t) atTop (𝓝 0) := by
  have h := (Real.continuous_rpow_const (q := (3:ℝ)⁻¹) (by positivity)).continuousAt.tendsto.comp
    (tendsto_const_div_atTop_nhds_zero_nat (t / gain))
  simpa [Function.comp_def,width,Real.zero_rpow (by norm_num : (3:ℝ)⁻¹ ≠ 0)] using! h

theorem width_right {t : ℝ} (ht : 0 < t) : Tendsto (width t) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨width_zero t, (eventually_gt_atTop 0).mono
    fun _ h => width_pos ht h⟩

theorem calibration {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * width t n ^ 3 = t / gain := by
  have h := Real.rpow_inv_natCast_pow (div_pos (div_pos ht gain_pos)
    (show 0 < (n:ℝ) by positivity)).le (by decide : (3:ℕ) ≠ 0)
  push_cast at h
  rw [width,h,mul_div_cancel₀ _ (by positivity)]

theorem summed {t : ℝ} (ht : 0 < t) {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * (width t n ^ 3 * e (width t n))) atTop (𝓝 0) := by
  have h := (he.comp (width_right ht)).const_mul (t / gain)
  rw [mul_zero] at h
  refine h.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn => ?_)
  simp only [Function.comp_apply,← mul_assoc,calibration ht hn]

theorem fourth_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n:ℝ) * width t n ^ 4) atTop (𝓝 0) := by
  simpa only [id,← pow_succ] using summed ht (e := id) nhdsWithin_le_nhds

variable {K D : Set Plane} {u v : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow D v)

def step (σ : ℝ) := minus Y σ 1 ∘ plus Y Z σ 1

theorem grid (σ : ℝ) (i : ℕ) (x : Plane) :
    (step Y Z σ)^[i] x = Z.Φ (i * (σ^3*gain)) x := by
  induction i with
  | zero => simp [Z.identity]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,step,Function.comp_apply,cycle,← Z.group]
    congr 2
    push_cast
    ring

theorem repeated {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (x : Plane) :
    (step Y Z (width t n))^[n] x = Z.Φ t x := by
  rw [grid,← mul_assoc,calibration ht hn,div_mul_cancel₀ _ gain_pos.ne']

end SingleControl.Reversal
