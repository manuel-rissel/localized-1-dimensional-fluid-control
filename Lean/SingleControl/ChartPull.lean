module
public import SingleControl.ChartApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # First derivatives after multiplication by a weight and change of coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket Set
open scoped ContDiff

variable {w f p : Plane → ℝ} {z : Plane → Plane} {x : Plane} {ε : ℝ}

def pull (w : Plane → ℝ) (z : Plane → Plane) (f : Plane → ℝ) :=
  fun x => w x * f (z x)

theorem derivative (hw : DifferentiableAt ℝ w x) (hz : DifferentiableAt ℝ z x)
    (hf : DifferentiableAt ℝ f (z x)) (e : Plane) :
    fderiv ℝ (pull w z f) x e = fderiv ℝ w x e * f (z x) +
      w x * ((fderiv ℝ z x e).1 * X f (z x) + (fderiv ℝ z x e).2 * Y f (z x)) := by
  have h := hw.hasFDerivAt.mul (hf.hasFDerivAt.comp x hz.hasFDerivAt)
  change HasFDerivAt (pull w z f) _ x at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul,Function.comp_apply, Hamilton.linear (fderiv ℝ f (z x)) (fderiv ℝ z x e)]
  unfold X Y one two
  ring

def size (w : Plane → ℝ) (z : Plane → Plane) (e x : Plane) :=
  |fderiv ℝ w x e| + |w x * (fderiv ℝ z x e).1| + |w x * (fderiv ℝ z x e).2|

theorem error (hw : DifferentiableAt ℝ w x) (hz : DifferentiableAt ℝ z x)
    (hf : DifferentiableAt ℝ f (z x)) (hp : DifferentiableAt ℝ p (z x))
    (h : |f (z x) - p (z x)| ≤ ε ∧ |X f (z x) - X p (z x)| ≤ ε ∧
      |Y f (z x) - Y p (z x)| ≤ ε) (e : Plane) :
    |fderiv ℝ (pull w z f) x e - fderiv ℝ (pull w z p) x e| ≤ size w z e x * ε := by
  rw [derivative hw hz hf,derivative hw hz hp]
  let a := fderiv ℝ w x e
  let b := w x * (fderiv ℝ z x e).1
  let c := w x * (fderiv ℝ z x e).2
  trans |a * (f (z x) - p (z x)) + b * (X f (z x) - X p (z x)) +
      c * (Y f (z x) - Y p (z x))|
  · apply le_of_eq; congr 1; unfold a b c; ring
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul a,abs_mul b,abs_mul c]
  change _ ≤ (|a| + |b| + |c|) * ε
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h.2.1 (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _))

end SingleControl.Chart
