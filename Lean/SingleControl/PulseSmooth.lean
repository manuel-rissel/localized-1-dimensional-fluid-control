module

public import SingleControl.PulseDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smoothness from bounds for mixed finite differences

For a small fixed positive interval the mean value theorem compares a
difference quotient with the difference quotient of an average. The latter
converges by the fundamental theorem of calculus. A bound on second mixed
differences makes the comparison error small uniformly in the increment.
We then pass all the higher difference bounds to the derivative.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Difference
open Set Filter Topology Real MeasureTheory

variable {f : ℝ → ℝ} {x y R C : ℝ}

lemma bound.one (hf : bound f 1 R C) (hx : |x| ≤ R) (hy : |y-x| ≤ 1) :
    |f y - f x| ≤ C * |y-x| := by
  have h := hf [y-x] rfl (by simp [small,hy]) x hx
  simp only [iter,Difference.delta,add_sub_cancel,abs_div] at h
  by_cases he : y = x
  · simp [he]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).mp h

lemma allBounds.continuous (hf : allBounds f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨C,hC,h⟩ := hf 1 |x| (abs_nonneg _)
  refine ⟨min 1 (ε/(C+1)),by positivity,?_⟩
  intro y hy
  rw [dist_eq] at hy ⊢
  have h₁ := (lt_min_iff.mp hy)
  have h₂ := (lt_div_iff₀ (by positivity)).mp h₁.2
  exact (h.one le_rfl h₁.1.le).trans_lt (by linarith [abs_nonneg (y-x)])

lemma limit_delta {v : ℝ} (hd : HasDerivAt f v x) :
    Tendsto (fun h => delta h f x) (𝓝[≠] 0) (𝓝 v) := by
  simpa only [delta,div_eq_mul_inv,mul_comm,smul_eq_mul] using hd.tendsto_slope_zero

private lemma compare_average (hf : Continuous f) (hf₂ : bound f 2 |x| C) (hC : 0 ≤ C)
    {d h : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hh : |h| ≤ 1) :
    |delta h f x - delta h (delta d (primitive f)) x| ≤ C * d := by
  have hdF (s : ℝ) : HasDerivAt (primitive f) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hq (s : ℝ) : HasDerivAt (delta h (primitive f)) (delta h f s) s := by
    have hu : HasDerivAt (fun w => primitive f (w+h)) (f (s+h)) s := by
      simpa using! (hdF (s+h)).comp s ((hasDerivAt_id' s).add_const h)
    exact (hu.fun_sub (hdF s)).div_const h
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope (delta h (primitive f)) (delta h f)
    (show x < x+d by linarith) (fun y _ => (hq y).continuousAt.continuousWithinAt)
    (fun y _ => hq y)
  rw [add_sub_cancel_left] at he
  rw [commute h d]
  change |delta h f x - (delta h (primitive f) (x+d) - delta h (primitive f) x)/d| ≤ _
  rw [← he,abs_sub_comm]
  have hw' : |w-x| ≤ d := by rw [abs_of_pos (sub_pos.mpr hw.1)]; linarith [hw.2]
  exact ((hf₂.delta hh).one le_rfl (hw'.trans hd')).trans
    (mul_le_mul_of_nonneg_left hw' hC)

lemma allBounds.differentiable (hf : allBounds f) : Differentiable ℝ f := by
  intro x
  obtain ⟨C,hC,hf₂⟩ := hf 2 |x| (abs_nonneg _)
  have hc : Cauchy (map (fun h => delta h f x) (𝓝[≠] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    let d := min 1 (ε/(8*(C+1)))
    have hd : 0 < d := by unfold d; positivity
    have hd' : d ≤ 1 := min_le_left _ _
    have hCd : C*d < ε/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 8*(C+1))).mp
        (show d ≤ ε/(8*(C+1)) from min_le_right _ _)
      linarith
    have hdf (y : ℝ) : HasDerivAt (primitive f) (f y) y :=
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
        (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
    have hdq : HasDerivAt (delta d (primitive f)) (delta d f x) x := by
      have hu : HasDerivAt (fun w => primitive f (w+d)) (f (x+d)) x := by
        simpa using! (hdf (x+d)).comp x ((hasDerivAt_id' x).add_const d)
      exact (hu.fun_sub (hdf x)).div_const d
    have hclose : ∀ᶠ h in 𝓝[≠] 0, dist (delta h f x) (delta d f x) < ε/2 := by
      filter_upwards [Metric.tendsto_nhds.mp (limit_delta hdq) (ε/4) (by positivity),
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with h hh hh'
      have h₁ : |h| ≤ 1 := by simpa [Metric.mem_ball,dist_eq] using (Metric.mem_ball.mp hh').le
      have h₂ := compare_average hf.continuous hf₂ hC hd hd' h₁
      refine (dist_triangle _ (delta h (delta d (primitive f)) x) _).trans_lt ?_
      rw [Real.dist_eq (delta h f x)]
      linarith
    refine ⟨{v | dist v (delta d f x) < ε/2},hclose,?_⟩
    intro y hy z hz
    change dist y _ < _ at hy
    change dist z _ < _ at hz
    exact (dist_triangle_right _ _ (delta d f x)).trans_lt (by linarith)
  obtain ⟨v,hv⟩ := CompleteSpace.complete hc
  have hlim : Tendsto (fun h => delta h f x) (𝓝[≠] 0) (𝓝 v) := hv
  have hder : HasDerivAt f v x := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [delta,div_eq_mul_inv,mul_comm,smul_eq_mul] using hlim
  exact hder.differentiableAt

lemma iter_limit (hd : Differentiable ℝ f) (l : List ℝ) (x : ℝ) :
    Tendsto (fun h => iter l (delta h f) x) (𝓝[≠] 0) (𝓝 (iter l (deriv f) x)) := by
  induction l generalizing x with
  | nil => exact limit_delta (hd x).hasDerivAt
  | cons k l ih => exact ((ih (x+k)).sub (ih x)).div_const k

lemma bound.derivative {n : ℕ} (h : bound f (n+1) R C) (hd : Differentiable ℝ f) :
    bound (deriv f) n R C := by
  intro l hl hs x hx
  refine le_of_tendsto (iter_limit hd l x).abs ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with k hk
  exact (h.delta (h := k) (by simpa [dist_eq] using (Metric.mem_ball.mp hk).le)) l hl hs x hx

lemma allBounds.derivative (h : allBounds f) : allBounds (deriv f) := by
  intro n R hR
  obtain ⟨C,hC,hb⟩ := h (n+1) R hR
  exact ⟨C,hC,hb.derivative h.differentiable⟩

lemma allBounds.iterated (h : allBounds f) (n : ℕ) : allBounds (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivative

theorem allBounds.smooth (h : allBounds f) : ContDiff ℝ (⊤ : ℕ∞) f :=
  contDiff_infty.mpr fun _ => contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun n _ => (h.iterated n).continuous,fun n _ => (h.iterated n).differentiable⟩

theorem bound.iterated {n : ℕ} (h : bound f n R C) (hf : allBounds f) (hx : |x| ≤ R) :
    |iteratedDeriv n f x| ≤ C := by
  induction n generalizing f with
  | zero => simpa [iter] using h [] rfl (by simp [small]) x hx
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (h.derivative hf.differentiable) hf.derivative

end SingleControl.Pulse.Difference
