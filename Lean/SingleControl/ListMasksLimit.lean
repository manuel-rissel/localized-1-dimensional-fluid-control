module
public import SingleControl.ListMasksPair
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence of the time masks tested against a continuous function -/
@[expose] public noncomputable section
namespace SingleControl.Joint.Mask
open Filter Set MeasureTheory Function
open scoped Topology ContDiff

variable (b : Mask) {t : ℝ} {D : ℝ → ℝ}

def correction (x : ℝ) := (∫ r in (0:ℝ)..x, b.f r) - x

theorem correction_periodic : Periodic b.correction 1 := by
  intro x
  unfold correction
  rw [b.periodic.intervalIntegral_add_eq_add 0 x b.smooth.continuous.intervalIntegrable,
    zero_add,b.mass]
  ring

theorem correction_continuous : Continuous b.correction :=
  (intervalIntegral.continuous_primitive b.smooth.continuous.intervalIntegrable 0).sub continuous_id

theorem fast_continuous (n : ℕ) : Continuous (b.fast n) :=
  b.smooth.continuous.comp (continuous_const.mul continuous_id)

def error (n : ℕ) (x : ℝ) := b.correction (((n:ℝ)+1)*x) / ((n:ℝ)+1)

theorem error_diff (n : ℕ) (x : ℝ) : HasDerivAt (b.error n) (b.fast n x - 1) x := by
  let y := ((n:ℝ)+1)*x
  have hd : HasDerivAt b.correction (b.f y - 1) y :=
    (intervalIntegral.integral_hasDerivAt_right (b.smooth.continuous.intervalIntegrable 0 y)
      (b.smooth.continuous.stronglyMeasurableAtFilter _ _) b.smooth.continuous.continuousAt).sub (hasDerivAt_id' y)
  have h := (hd.comp x ((hasDerivAt_id' x).const_mul ((n:ℝ)+1))).div_const ((n:ℝ)+1)
  have hp : (n:ℝ)+1 ≠ 0 := by positivity
  rw [mul_one,mul_div_cancel_right₀ _ hp] at h
  exact h

theorem error_cont (n : ℕ) : Continuous (b.error n) :=
  continuous_iff_continuousAt.mpr fun x => (b.error_diff n x).continuousAt

theorem error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, ‖b.error n x‖ ≤ C * (1 / ((n:ℝ)+1)) := by
  obtain ⟨C,hc,h⟩ := period_bound b.correction_continuous b.correction_periodic
  refine ⟨C,hc,fun n x => ?_⟩
  rw [Real.norm_eq_abs,error,abs_div,abs_of_pos (show (0:ℝ) < n+1 by positivity),mul_one_div]
  exact div_le_div_of_nonneg_right (h _) (by positivity)

theorem error_zero (x : ℝ) : Tendsto (fun n => b.error n x) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := b.error_bound
  exact squeeze_zero_norm (fun n => hc n x)
    (by simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)

theorem remainder (hD : Continuous D) (t : ℝ) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, b.error n s * D s) atTop (𝓝 0) := by
  obtain ⟨C,hp,hc⟩ := b.error_bound
  obtain ⟨K,hK⟩ := (isCompact_uIcc (a := 0) (b := t)).exists_bound_of_continuousOn hD.continuousOn
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const K
  refine squeeze_zero_norm (fun n => ?_) (by
    simpa only [mul_zero,zero_mul] using h.mul_const |t-0|)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [norm_mul]
  exact mul_le_mul (hc n x) (hK x (Ioc_subset_Icc_self hx)) (norm_nonneg _) (by positivity)

theorem smooth_test (hD : ContDiff ℝ ∞ D) (t : ℝ) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, b.fast n s * D s) atTop
      (𝓝 (∫ s in (0:ℝ)..t, D s)) := by
  have h := (((b.error_zero t).mul_const (D t)).sub ((b.error_zero 0).mul_const (D 0))).sub
    (b.remainder (hD.continuous_deriv (by simp)) t)
  have hg := h.add_const (∫ s in (0:ℝ)..t, D s)
  simp only [zero_mul,sub_zero,zero_add] at hg
  apply hg.congr'
  refine Eventually.of_forall (fun n => ?_)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := t) (b.error_cont n).continuousOn hD.continuous.continuousOn
    (fun s _ => b.error_diff n s) (fun s _ => (hD.differentiable (by simp) s).hasDerivAt)
    (((b.fast_continuous n).sub continuous_const).intervalIntegrable _ _)
    ((hD.continuous_deriv (by simp)).intervalIntegrable _ _)
  have hi : IntervalIntegrable (fun s => (b.fast n s - 1)*D s) volume 0 t :=
    (((b.fast_continuous n).sub continuous_const).mul hD.continuous).intervalIntegrable _ _
  have hu : b.error n t * D t - b.error n 0 * D 0 -
      (∫ s in (0:ℝ)..t, b.error n s * deriv D s) =
      (∫ s in (0:ℝ)..t, (b.fast n s - 1)*D s) := by linarith only [he]
  dsimp only
  rw [hu,← intervalIntegral.integral_add hi (hD.continuous.intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

theorem continuous_test (hD : Continuous D) (t : ℝ) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, b.fast n s * D s) atTop
      (𝓝 (∫ s in (0:ℝ)..t, D s)) := by
  obtain ⟨C,hC,hbound⟩ := period_bound b.smooth.continuous b.periodic
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2 / (C+1) / (|t-0|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,happrox,_⟩ := hD.exists_contDiff_approx ⊤ (continuous_const (y := δ)) (fun _ => hd)
  filter_upwards [Metric.tendsto_nhds.mp (b.smooth_test hg t) (ε/2) (by positivity)] with n hn
  have hi : IntervalIntegrable (fun s => b.fast n s * D s) volume 0 t :=
    ((b.fast_continuous n).mul hD).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s => b.fast n s * g s) volume 0 t :=
    ((b.fast_continuous n).mul hg.continuous).intervalIntegrable _ _
  have he : ‖((∫ s in (0:ℝ)..t, b.fast n s * D s) - (∫ s in (0:ℝ)..t, D s)) -
      ((∫ s in (0:ℝ)..t, b.fast n s * g s) - (∫ s in (0:ℝ)..t, g s))‖ ≤ ε/2 := by
    have hx := hi.sub (hD.intervalIntegrable _ _)
    have hy := hj.sub (hg.continuous.intervalIntegrable _ _)
    rw [← intervalIntegral.integral_sub hi (hD.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub hj (hg.continuous.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub hx hy]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := (C+1)*δ) ?_) ?_
    · intro x _
      rw [show b.fast n x * D x - D x - (b.fast n x * g x - g x) =
        (b.fast n x - 1) * (D x - g x) by ring, norm_mul]
      have hu : ‖b.fast n x - 1‖ ≤ C + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, Real.norm_eq_abs]
        exact add_le_add_left (hbound _) _
      exact mul_le_mul hu (by rw [← dist_eq_norm,dist_comm]; exact (happrox x).le)
        (norm_nonneg _) (by positivity)
    · calc
        _ ≤ (C+1)*δ*(|t-0|+1) := by gcongr; linarith
        _ = ε/2 := by
          rw [mul_assoc, show δ*(|t-0|+1) = ε/2/(C+1) from
            div_mul_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
  rw [dist_eq_norm] at hn ⊢
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ ((∫ s in (0:ℝ)..t, b.fast n s * g s) - (∫ s in (0:ℝ)..t, g s))) (by linarith only [he, hn])

end SingleControl.Joint.Mask

