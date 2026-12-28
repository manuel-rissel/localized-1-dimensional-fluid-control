module
public import SingleControl.CalibrationDenseSamples
public import SingleControl.PulsePrefix
public import SingleControl.PulseDualLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Density argument for the two sampled moments -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 800000

variable {Γ A : Set Plane} {T a b t x y j h τ V C : ℝ} {u g : ℝ → ℝ}
  {n : ℕ} {p : Fin n → Slot} {v : Fin n → ℝ}

variable {w : Cone.Rough.V (interior A) T} {d : Scalar (interior A)}

theorem dual_limit (dom : Domain (interior A) Γ) {F : ℕ → Scalar (interior A) → ℝ} {G : Scalar (interior A) → ℝ}
    (hF : ∀ n d e, |F n d - F n e| ≤ C * ‖d-e‖)
    (hG : ∀ d e, |G d - G e| ≤ V * ‖d-e‖)
    (h : ∀ w, Tendsto (fun n => F n (potentialMap dom w)) atTop (𝓝 (G (potentialMap dom w))))
    (d : Scalar (interior A)) : Tendsto (fun n => F n d) atTop (𝓝 (G d)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < |C+V| + 1 := by positivity
  obtain ⟨w,hw⟩ := Metric.denseRange_iff.mp (potential_dense dom) d
    (ε / 2 / (|C+V| + 1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hp] at hw
  have he : (C+V) * ‖d-potentialMap dom w‖ < ε/2 :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans_lt (by rwa [mul_comm])
  filter_upwards [Metric.tendsto_nhds.mp (h w) (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hs := abs_sub_le (F n d) (F n (potentialMap dom w)) (G d)
  have ht := abs_sub_le (F n (potentialMap dom w)) (G (potentialMap dom w)) (G d)
  rw [abs_sub_comm (G (potentialMap dom w))] at ht
  rw [add_mul] at he
  linarith only [hs,ht,he,hn,hF n d (potentialMap dom w),hG d (potentialMap dom w)]

theorem compare_limits {f g e : ℕ → ℝ} {x : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (he : Tendsto e atTop (𝓝 0)) (hh : ∀ n, |g n - f n| ≤ e n) :
    Tendsto g atTop (𝓝 x) := by
  have ht : Tendsto (fun n => g n - f n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hh) he
  simpa only [sub_add_cancel,zero_add] using ht.add hf

theorem signed_lip {a b t μ : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (w : Cone.Rough.V (interior A) T) (d e : Scalar (interior A)) :
    |μ*integrated a b t w d - μ*integrated a b t w e| ≤
      (|μ| * (∫ r in Ioc a b ∩ Iic t, ‖curl (interior A) (w r)‖)) * ‖d-e‖ := by
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (integrated_bound ha hb t w d e) (abs_nonneg _)

end SingleControl.Calibration
