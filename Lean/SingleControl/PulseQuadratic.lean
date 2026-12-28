module

public import SingleControl.PulseShield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Strict comparison using a quadratic polynomial

A multiple of the square of the first Cartesian coordinate
contributes a constant to the Laplacian on the whole region.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {A : Set Plane} {ψ : Plane → ℝ}

def polynomial (c : ℝ) (x : Plane) := c*x.1^2

private abbrev proj := ContinuousLinearMap.fst ℝ ℝ ℝ

private lemma grad_poly (c : ℝ) :
    fderiv ℝ (polynomial c) = fun x : Plane => (2*c*x.1) • proj := by
  funext x
  have h := ((proj.hasFDerivAt (x := x)).pow 2).const_mul c
  refine h.fderiv.trans ?_
  rw [smul_smul]
  congr 1
  simp [proj]
  ring

private lemma second_poly (c : ℝ) (x : Plane) :
    HasFDerivAt (fderiv ℝ (polynomial c)) (((2*c) • proj).smulRight proj) x := by
  rw [grad_poly]
  exact (proj.hasFDerivAt.const_mul (2*c)).smul_const proj

namespace Twice
variable (h : Twice A ψ)
include h

lemma negate : Twice A (-ψ) where
  cont := h.cont.neg
  first x hx := (h.first x hx).neg
  second x hx := by
    have he : fderiv ℝ (-ψ) = -fderiv ℝ ψ := by funext y; exact fderiv_neg
    rw [he]
    exact (h.second x hx).neg

private lemma gradient_add {x : Plane} (hx : x ∈ interior A) (c : ℝ) :
    fderiv ℝ (ψ + polynomial c) =ᶠ[𝓝 x] fderiv ℝ ψ + fderiv ℝ (polynomial c) := by
  have hd : Differentiable ℝ (polynomial c) := by unfold polynomial; fun_prop
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  exact ((h.first _ hy).hasFDerivAt.add (hd y).hasFDerivAt).fderiv

lemma add_poly (c : ℝ) : Twice A (ψ + polynomial c) where
  cont := h.cont.add (show Continuous (polynomial c) by unfold polynomial; fun_prop).continuousOn
  first x hx := (h.first x hx).add (by unfold polynomial; fun_prop)
  second x hx := ((h.second _ hx).add (second_poly c x).differentiableAt).congr_of_eventuallyEq
    (h.gradient_add hx c)

lemma laplace_add_poly {x : Plane} (hx : x ∈ interior A) (c : ℝ) :
    laplace (ψ + polynomial c) x = laplace ψ x + 2*c := by
  have he := (h.gradient_add hx c).fderiv_eq (𝕜 := ℝ)
  rw [((h.second _ hx).hasFDerivAt.add (second_poly c x)).fderiv] at he
  simp [laplace,Hess,he,proj]
  ring

end Twice

lemma laplace_neg (ψ : Plane → ℝ) (x : Plane) : laplace (-ψ) x = -laplace ψ x := by
  have he : fderiv ℝ (-ψ) = -fderiv ℝ ψ := by funext y; exact fderiv_neg
  simp [laplace,Hess,he,fderiv_neg,add_comm]

end SingleControl.Pulse.Cartesian
