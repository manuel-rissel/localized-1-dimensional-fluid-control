module
public import SingleControl.JumpEnergySmooth
import SingleControl.PulseJump

/-! # Continuity of the integrated projected residual on an L² force ball -/
@[expose] public noncomputable section
namespace SingleControl.JumpEnergy
open Set Filter MeasureTheory
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem integral_limit (hT : 0 ≤ T) (A : E →L[ℝ] E) {F G : ℝ → E} {P : ℕ → ℝ → E}
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (hp : ∀ n, MemLp (P n) 2 τ)
    (he : Tendsto (fun n => ∫ s in Icc 0 T, ‖P n s-F s‖^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in (0:ℝ)..T, ‖A (P n s - G s)‖) atTop
      (𝓝 (∫ s in (0:ℝ)..T, ‖A (F s - G s)‖)) := by
  have hi {f : ℝ → E} (h : MemLp f 2 τ) :
      Integrable (fun s => ‖A (f s-G s)‖) τ :=
    ((A.comp_memLp' (h.sub hg)).integrable (by norm_num)).norm
  have hl := (he.sqrt.const_mul (Real.sqrt (∫ _s in Icc 0 T, (1:ℝ)^2))).const_mul ‖A‖
  rw [Real.sqrt_zero,mul_zero,mul_zero] at hl
  simp only [intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hl
  have hd := (hp n).sub hf
  have hm : MemLp (fun s => ‖P n s-F s‖) 2 τ := hd.norm
  have hc := Pulse.Cartesian.cauchy_abs (memLp_const (1:ℝ)) hm
  simp only [abs_one,one_mul,abs_norm] at hc
  rw [dist_eq_norm,← integral_sub (hi (hp n)) (hi hf)]
  refine (norm_integral_le_of_norm_le ((hm.integrable (by norm_num)).const_mul ‖A‖)
    ?_).trans ?_
  · filter_upwards with s
    rw [Real.norm_eq_abs]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [← map_sub,sub_sub_sub_cancel_right]
    exact A.le_opNorm _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

end SingleControl.JumpEnergy

