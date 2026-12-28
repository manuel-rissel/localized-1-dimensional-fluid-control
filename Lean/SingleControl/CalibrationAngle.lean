module
public import SingleControl.CalibrationGap
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The limit as the geometric angle tends to zero -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 2400000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {T : ℝ}

section
variable {C L δ : ℝ} {E : Set Plane} {f : Frame L}
  {e : ℕ → Wall L} {r : ℕ → Lp ℝ 2 (time T)}

theorem errors_zero (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (he : Tendsto e atTop (𝓝 0)) {R : ℝ} (hr : ∀ n, ‖r n‖ ≤ R) :
    Tendsto (fun n => errorLoad tube dom (e n) (r n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => ‖wallLoad tube dom‖ * ‖e n‖ * ‖curl (interior A)‖ * R)
      atTop (𝓝 0) := by
    simpa using (((he.norm.const_mul ‖wallLoad tube dom‖).mul_const ‖curl (interior A)‖).mul_const R)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  exact (error_size tube dom (e n) (r n)).trans (mul_le_mul_of_nonneg_left (hr n) (by positivity))

theorem angles_zero {θ : ℕ → ℝ} (ht : Tendsto θ atTop (𝓝 0))
    (hc : ∀ n, ‖e n‖ ≤ C*θ n*√L) :
    Tendsto e atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hc
    (by simpa using ((ht.const_mul C).mul_const √L))

variable {M' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)} {μ' : ℕ → ℝ}

theorem motions_zero {θ : ℕ → ℝ} (ht : Tendsto θ atTop (𝓝 0))
    (hc : ∀ n, ‖M' n‖ ≤ C*θ n)
    (hμ : Tendsto μ' atTop (𝓝 0)) (N : Scalar (interior A) →L[ℝ] H (interior A)) :
    Tendsto (fun n => ‖M' n + μ' n • N‖) atTop (𝓝 0) := by
  have hm : Tendsto M' atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hc (by simpa using ht.const_mul C))
  have h := (hm.add (hμ.smul_const N)).norm
  have hz : (0 : ℝ) • N = 0 := zero_smul ℝ N
  rw [zero_add,hz,norm_zero] at h
  exact h

end

variable {K C : ℝ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {a b : ℝ} {w : Cone.Rough.V (interior A) T}
  {F : ℕ → Load (interior A) T} {D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {L δ : ℝ} {E : Set Plane} {f : Frame L}
  {e : ℕ → Wall L} {r : ℕ → Lp ℝ 2 (time T)}
  {M' N' : ℕ → Scalar (interior A) →L[ℝ] H (interior A)} {μ' : ℕ → ℝ}
  {D₀ : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {x : H (interior A)} {x' : ℕ → H (interior A)} {u : ℕ → Cone.Rough.V (interior A) T}
  {U : ℕ → ℝ → H (interior A)} {W : ℝ → H (interior A)} {d : ℕ → Lp ℝ 2 (time T)}

theorem angle_terminal (tube : Tube f A E δ) {s : ℝ} (hs : 0 < s) (hT : s < T)
    (hx : Tendsto x' atTop (𝓝 x)) (hF : Tendsto F atTop (𝓝 G))
    (he : Tendsto e atTop (𝓝 0)) {R : ℝ} (hr : ∀ n, ‖r n‖ ≤ R)
    (hd : ∀ n, DriftDistance (D₀ n) B (d n)) (hd₀ : Tendsto d atTop (𝓝 0))
    (hb : ∀ n, Bounded (D₀ n) C)
    (hw : ∀ n, Transported (D' n) (window a b (μ' n) (M' n) (N' n)))
    (hm : Tendsto (fun n => ‖M' n + μ' n • N' n‖) atTop (𝓝 0))
    (hu : ∀ n, Path l 1 (x' n) (u n)
      ((F n + errorLoad tube dom (e n) (r n)) + (D₀ n + D' n) (u n)) (U n))
    (hz : Path l 1 x w (G+B w) W)
    {j : Lp (H (interior A)) 2 (time T)} {j' : ℕ → Lp (H (interior A)) 2 (time T)}
    (hf : Tendsto j' atTop (𝓝 j))
    (hi : ∀ n, FinalBalance l s (j' n) (u n) (U n))
    (hf₀ : FinalBalance l s j w W) :
    Tendsto (fun n => curl (interior A) (strongValue (interior A) (U n T))) atTop
      (𝓝 (curl (interior A) (strongValue (interior A) (W T)))) := by
  have hh := hF.add (errors_zero tube dom he hr)
  rw [add_zero] at hh
  have h₁ := (hm.const_mul ‖curl (interior A)‖).const_add C
  rw [mul_zero,add_zero] at h₁
  exact stable_terminal dom hs hT hx hh
    (fun n => gap_sum (drift_gap (window_bound (hw n)) (norm_nonneg _) (D₀ n)) (hd n))
    (gaps_zero (const_zero hm) hd₀) h₁ (fun n => drift_add (window_bound (hw n)) (hb n))
    hu hz hf hi hf₀

end SingleControl.Calibration
