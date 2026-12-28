module
public import SingleControl.Poisson
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-! # Brackets of imaginary powers in a conformal chart -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary.Spatial Complex
open scoped ComplexConjugate

def harmonicPower (z : Plane → ℂ) (m : ℕ) (x : Plane) : ℝ := (z x ^ (m+1)).im

variable {z : Plane → ℂ} {x : Plane}

theorem differential_power (hd : DifferentiableAt ℝ z x) (i : ℕ) (v : Plane) :
    fderiv ℝ (harmonicPower z i) x v =
      (i+1:ℝ) * (z x ^ i * fderiv ℝ z x v).im := by
  have he := imCLM.hasFDerivAt.comp x (hd.hasFDerivAt.pow (i+1))
  change HasFDerivAt (harmonicPower z i) _ x at he
  rw [he.fderiv]
  simp [nsmul_eq_mul,mul_assoc]

theorem poisson_power (hd : DifferentiableAt ℝ z x)
    (hc : fderiv ℝ z x two = I * fderiv ℝ z x one) (i j : ℕ) :
    poisson (harmonicPower z i) (harmonicPower z j) x =
      (i+1:ℝ)*(j+1:ℝ) * ‖fderiv ℝ z x one‖^2 * (z x ^ i * conj (z x ^ j)).im := by
  simp only [poisson,differential_power hd,hc,Complex.sq_norm]
  simp only [Complex.normSq_apply, mul_im, mul_re, conj_im, conj_re, I_re, I_im]
  ring

end SingleControl.Bracket
