module
public import SingleControl.ConformalPowers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Generation of odd polynomials by brackets of length two -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary.Spatial Complex Set
open scoped ComplexConjugate

def pair (i j : ℕ) (u : ℂ) : ℝ := (u ^ i * conj (u ^ j)).im

theorem real_pair (i j : ℕ) (u : ℂ) :
    u.re * pair i j u = (pair (i+1) j u + pair i (j+1) u) / 2 := by
  simp only [pair, pow_succ, mul_im, mul_re, conj_im, conj_re]
  ring

theorem square_pair (i j : ℕ) (u : ℂ) :
    u.im ^ 2 * pair i j u =
      (2 * pair (i+1) (j+1) u - pair (i+2) j u - pair i (j+2) u) / 4 := by
  simp only [pair, pow_succ, mul_im, mul_re, conj_im, conj_re]
  ring

variable {X : Type*} (V : Submodule ℝ (X → ℝ)) (z : X → ℂ) (w : X → ℝ)

theorem weighted_pair (h : ∀ i j, (fun x => w x * pair i j (z x)) ∈ V)
    (a b i j : ℕ) :
    (fun x => w x * (z x).re ^ a * (z x).im ^ (2*b) * pair i j (z x)) ∈ V := by
  induction a generalizing i j with
  | succ a ih =>
    convert V.smul_mem (1/2 : ℝ) (V.add_mem (ih (i+1) j) (ih i (j+1))) using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, pow_succ]
    linear_combination w x * (z x).re ^ a * (z x).im ^ (2*b) * real_pair i j (z x)
  | zero =>
    induction b generalizing i j with
    | zero => simpa using h i j
    | succ b ih =>
      convert V.smul_mem (1/4 : ℝ) (V.sub_mem (V.sub_mem (V.smul_mem (2 : ℝ)
        (ih (i+1) (j+1))) (ih (i+2) j)) (ih i (j+2))) using 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, pow_zero, mul_one,
        Nat.mul_succ, pow_add]
      linear_combination w x * (z x).im ^ (2*b) * square_pair i j (z x)

def family (U : Set Plane) (c : Plane → ℂ) : Set (U → ℝ) :=
  {f | ∃ i j, f = fun x : U => poisson (harmonicPower c i) (harmonicPower c j) x}

/-- On every regular part of the chart the span contains all the weighted
monomials odd under reflection across the real axis. -/
theorem odd_monomial (U : Set Plane) (c : Plane → ℂ)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ c x)
    (hc : ∀ x ∈ U, fderiv ℝ c x two = I * fderiv ℝ c x one) (a b : ℕ) :
    (fun x : U => ‖fderiv ℝ c x one‖ ^ 2 * (c x).re ^ a * (c x).im ^ (2*b+1)) ∈
      Submodule.span ℝ (family U c) := by
  let S := Submodule.span ℝ (family U c)
  have h (i j : ℕ) :
      (fun x : U => ‖fderiv ℝ c x one‖ ^ 2 * pair i j (c x)) ∈ S := by
    have hmem : (fun x : U => poisson (harmonicPower c i) (harmonicPower c j) x) ∈ S :=
      Submodule.subset_span ⟨i,j,rfl⟩
    convert S.smul_mem (((i+1:ℝ)*(j+1:ℝ))⁻¹) hmem using 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, poisson_power (hd x x.2) (hc x x.2), mul_assoc,
      inv_mul_cancel_left₀ (by positivity : (i+1:ℝ)*(j+1:ℝ) ≠ 0)]
    rfl
  simpa only [pair, pow_one, pow_zero, map_one, one_mul, mul_one, pow_succ, mul_assoc] using
    weighted_pair S (fun x : U => c x) (fun x => ‖fderiv ℝ c x one‖ ^ 2) h a b 1 0

end SingleControl.Bracket
