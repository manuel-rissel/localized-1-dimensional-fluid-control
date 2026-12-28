module
public import SingleControl.PulseTwoPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A modulus of continuity for half-line heat flow with a source

The spatial drift is the same at both points. The barrier is the product
of a decaying weight at the nearer point and an increasing concave function
of the separation. It controls the forcing by its absolute value alone.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Modulus
open Set MeasureTheory Filter Topology Real

def S (B k t y : ℝ) := 2*B * exp (k*t-y)
def Q (B k t x y : ℝ) := 2*B * exp (k*t-k*x+(k-1)*y)
def V (B k t x y : ℝ) := S B k t y - Q B k t x y
def X (B k t x y : ℝ) := k * Q B k t x y
def Y (B k t x y : ℝ) := -S B k t y - (k-1)*Q B k t x y
def XX (B k t x y : ℝ) := -k^2*Q B k t x y
def YY (B k t x y : ℝ) := S B k t y - (k-1)^2*Q B k t x y

lemma dx (B k t x y : ℝ) :
    HasDerivAt (fun v => V B k t v y) (X B k t x y) x := by
  have h := (((((hasDerivAt_id' x).const_mul k).const_sub (k*t)).add_const ((k-1)*y)).exp).const_mul (2*B)
  refine (h.const_sub (S B k t y)).congr_deriv ?_
  unfold X Q
  ring

lemma dxx (B k t x y : ℝ) :
    HasDerivAt (fun v => X B k t v y) (XX B k t x y) x := by
  have h := (((((hasDerivAt_id' x).const_mul k).const_sub (k*t)).add_const ((k-1)*y)).exp).const_mul (2*B)
  refine (h.const_mul k).congr_deriv ?_
  unfold XX Q
  ring

lemma dy (B k t x y : ℝ) : HasDerivAt (V B k t x) (Y B k t x y) y := by
  have h := (((((hasDerivAt_id' y).const_mul (k-1)).const_add (k*t-k*x)).exp).const_mul (2*B))
  have g := (((hasDerivAt_id' y).const_sub (k*t)).exp).const_mul (2*B)
  refine (g.fun_sub h).congr_deriv ?_
  unfold Y S Q
  ring

lemma dyy (B k t x y : ℝ) : HasDerivAt (Y B k t x) (YY B k t x y) y := by
  have h := (((((hasDerivAt_id' y).const_mul (k-1)).const_add (k*t-k*x)).exp).const_mul (2*B))
  have g := (((hasDerivAt_id' y).const_sub (k*t)).exp).const_mul (2*B)
  refine (g.neg.fun_sub (h.const_mul (k-1))).congr_deriv ?_
  unfold YY S Q
  ring

lemma dt (B k t x y : ℝ) :
    HasDerivAt (fun s => V B k s x y) (k * V B k t x y) t := by
  have h := (((((hasDerivAt_id' t).const_mul k).sub_const (k*x)).add_const ((k-1)*y)).exp).const_mul (2*B)
  have g := ((((hasDerivAt_id' t).const_mul k).sub_const y).exp).const_mul (2*B)
  refine (g.fun_sub h).congr_deriv ?_
  unfold V S Q
  ring

variable {B k t x y a : ℝ}

lemma diag (B k t x : ℝ) : V B k t x x = 0 := by
  unfold V S Q
  rw [show k*t-k*x+(k-1)*x = k*t-x by ring,sub_self]

lemma pos (hB : 0 ≤ B) (hk : 2 ≤ k) (hyx : y ≤ x) :
    0 ≤ V B k t x y := by
  unfold V S Q
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by nlinarith)) (by positivity))

lemma source (hB : 0 ≤ B) (hk : 2 ≤ k) (ha : |a| ≤ k-2)
    (ht : 0 ≤ t) (hyx : y ≤ x) :
    2 * B * exp (-y) ≤ k * V B k t x y - XX B k t x y - YY B k t x y -
      a * (X B k t x y + Y B k t x y) := by
  have h₀ : 2 * B * exp (-y) ≤ S B k t y :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
  have h₁ := mul_nonneg (show 0 ≤ k-2+a by linarith [(abs_le.mp ha).1])
    (pos (t := t) hB hk hyx)
  have h₂ := mul_nonneg (show 0 ≤ 2*k*(k-1)-1 by nlinarith)
    (show 0 ≤ Q B k t x y by unfold Q; positivity)
  unfold V at h₁
  unfold V XX YY X Y
  linarith only [h₀,h₁,h₂]

lemma boundary (hB : 0 ≤ B) (hk : 2 ≤ k) (ha : |a| ≤ k-2)
    (ht : 0 ≤ t) (hx : 0 ≤ x) :
    B * exp (-x) ≤ k * V B k t x 0 - XX B k t x 0 - a * X B k t x 0 := by
  have h₀ : B * exp (-x) ≤ S B k t 0 :=
    mul_le_mul (by linarith) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)
  have h₁ := mul_nonneg (show 0 ≤ k-1 by linarith) (pos (t := t) hB hk hx)
  have h₂ := mul_nonneg (show 0 ≤ k*(k-a)-1 by nlinarith [(abs_le.mp ha).2])
    (show 0 ≤ Q B k t x 0 by unfold Q; positivity)
  unfold V at h₁
  unfold V XX X
  linarith only [h₀,h₁,h₂]

end SingleControl.Pulse.Modulus
