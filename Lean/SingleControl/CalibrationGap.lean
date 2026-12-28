module
public import SingleControl.CalibrationStability
public import SingleControl.CalibrationTransport
public import SingleControl.CalibrationReceiving
public import SingleControl.ConeVelocityEstimate
import Mathlib.Tactic.Positivity

/-! # Combining the background and calibration transport errors -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1400000

variable {Ω Γ : Set Plane} {T t K C M : ℝ} {l : VelocityInterpolation Ω K}
  {B B' : V Ω T →L[ℝ] Load Ω T} {d : Lp ℝ 2 (time T)}

variable {x y : H Ω} {u : V Ω T} {U : ℝ → H Ω} {F : Load Ω T}
  {J : ℝ → X Ω → ℝ}

variable {x' : ℕ → H Ω} {F' : ℕ → Load Ω T} {D : ℕ → V Ω T →L[ℝ] Load Ω T}
  {e : ℕ → Lp ℝ 2 (time T)} {u : ℕ → V Ω T} {U : ℕ → ℝ → H Ω}
  {J : ℕ → ℝ → X Ω → ℝ}

variable {G : Load Ω T} {E : V Ω T →L[ℝ] Load Ω T} {w : V Ω T}


def absolute (d : Lp ℝ 2 (time T)) : Lp ℝ 2 (time T) := (Lp.memLp d).norm.toLp _

theorem absolute_eq (d : Lp ℝ 2 (time T)) :
    ⇑(absolute d) =ᵐ[time T] fun t => ‖d t‖ := (Lp.memLp d).norm.coeFn_toLp

theorem absolute_zero (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => absolute (e n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using he.norm)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [absolute_eq (e n)] with t ht
  rw [ht,norm_norm]

private theorem merge_gap {a b c x y z r s t : ℝ} (h : ‖t‖ = ‖r‖ + ‖s‖)
    (h₁ : |x-y| ≤ a*‖r‖*b*c) (h₂ : |y-z| ≤ a*‖s‖*b*c) :
    |x-z| ≤ a*‖t‖*b*c := by
  rw [h,mul_add,add_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem gap_sum {d' : Lp ℝ 2 (time T)}
    (hc : DriftDistance E B' d) (hd : DriftDistance B' B d') :
    DriftDistance E B (absolute d + absolute d') := by
  intro v
  filter_upwards [hc v,hd v,Lp.coeFn_add (absolute d) (absolute d'),absolute_eq d,
    absolute_eq d'] with t h₁ h₂ ht h₃ h₄
  intro z
  have hh : ‖(absolute d + absolute d') t‖ = ‖d t‖ + ‖d' t‖ := by
    rw [ht,Pi.add_apply,h₃,h₄,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact merge_gap hh (h₁ z) (h₂ z)

theorem const_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => Lp.const 2 (time T) (r n)) atTop (𝓝 0) := by
  let L : ℝ →L[ℝ] Lp ℝ 2 (time T) := Lp.constL 2 (time T) ℝ
  have he := (L.continuous.tendsto _).comp hr
  rw [map_zero] at he
  exact he

theorem gaps_zero {d' : ℕ → Lp ℝ 2 (time T)}
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d' atTop (𝓝 0)) :
    Tendsto (fun n => absolute (e n) + absolute (d' n)) atTop (𝓝 0) := by
  simpa only [add_zero] using (absolute_zero he).add (absolute_zero hd)

end SingleControl.Calibration
