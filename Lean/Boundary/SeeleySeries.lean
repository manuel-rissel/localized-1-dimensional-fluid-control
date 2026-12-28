module
public import Boundary.SeeleyContinuous
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Ring

/-!
# Differentiation on the reflected half-plane

Each normal derivative contributes a factor of the dilation.
A pair of consecutive moment estimates therefore gives a summable
majorant for the operator norm of the derivative series.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Seeley
open Spatial

private theorem row_sum {u v : ℕ → ℝ} (hu : Summable u) (hv : Summable v) :
    (∑' n, row (u n) (v n)) = row (∑' n, u n) (∑' n, v n) :=
  ((hu.hasSum.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hv.hasSum.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).tsum_eq

private theorem term_derivative {f g h : Plane → ℝ}
    (hd : ∀ x : Plane, x.1 < 0 → HasFDerivAt f (row (g x) (h x)) x)
    (a : ℕ → ℝ) (k n : ℕ) (x : Plane) (hx : 0 < x.1)
    (hn : scale n < 0) :
    HasFDerivAt (fun y : Plane => a n * (scale n)^k * f (scale n * y.1,y.2))
      (row (a n * (scale n)^(k+1) * g (scale n * x.1,x.2))
        (a n * (scale n)^k * h (scale n * x.1,x.2))) x := by
  let A := (scale n • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha := hd (A x) (mul_neg_of_neg_of_pos hn hx)
  apply ((ha.comp x A.hasFDerivAt).const_smul (a n * (scale n)^k)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change a n * (scale n)^k * (g (scale n*x.1,x.2) * (scale n*v.1) +
    h (scale n*x.1,x.2) * v.2) = _
  rw [row_apply,pow_succ]
  ring

theorem Weights.positive_deriv {a : ℕ → ℝ} (ha : Weights a) {S : Set (Plane → ℝ)}
    (hr : Regular S) {f g h : Plane → ℝ} (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S)
    (hd : ∀ x : Plane, x.1 < 0 → HasFDerivAt f (row (g x) (h x)) x)
    (k : ℕ) (x : Plane) (hx : 0 < x.1) :
    HasFDerivAt (extend a k f) (row (extend a (k+1) g x) (extend a k h x)) x := by
  let V := {y : Plane | 0 < y.1}
  have ho : IsOpen V := isOpen_lt continuous_const continuous_fst
  have hc : IsPreconnected V :=
    (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).isPreconnected
  let t := fun (u : Plane → ℝ) (l n : ℕ) (y : Plane) =>
    a n * (scale n)^l * u (scale n * y.1,y.2)
  let D := fun n y => row (t g (k+1) n y) (t h k n y)
  have ht : ∀ n y, y ∈ V → HasFDerivAt (t f k n) (D n y) y :=
    fun n y hy => term_derivative hd a k n y hy (scale_neg n)
  obtain ⟨M,hM⟩ := hr.bound g hg
  obtain ⟨N,hN⟩ := hr.bound h hh
  let B := fun n => ‖a n * (scale n)^(k+1)‖ * M * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    ‖a n * (scale n)^k‖ * N * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hb : Summable B :=
    (((ha (k+1)).summable.norm.mul_right M).mul_right _).add
      (((ha k).summable.norm.mul_right N).mul_right _)
  have hD (n : ℕ) (y : Plane) (_ : y ∈ V) : ‖D n y‖ ≤ B n := by
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))) (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hN _) (norm_nonneg _))) (norm_nonneg _)
  have hd' := hasFDerivAt_tsum_of_isPreconnected hb ho hc ht hD (show x ∈ V from hx)
    (ha.series hr hf k x) (show x ∈ V from hx)
  refine (hd'.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · simp only [extend,ite_eq_right hx.not_ge]
    exact row_sum (ha.series hr hg (k+1) x) (ha.series hr hh k x)
  · exact (ho.eventually_mem (show x ∈ V from hx)).mono
      fun y hy => ite_eq_right (show ¬ y.1 ≤ 0 from not_le.mpr hy)

end LocalizedBoundary.Seeley
