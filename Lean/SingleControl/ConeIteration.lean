module
public import SingleControl.ConeEnvelope
import Mathlib.Tactic.Linarith

/-! # Bounds on iterates and their consecutive differences -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set MeasureTheory Filter Topology Real
set_option maxHeartbeats 540000
variable {q : ℕ → ℝ → ℝ} {T A C : ℝ}

theorem bounded_steps (hq : ∀ n, ContinuousOn (q (n+1)) (Icc 0 T))
    (h₀ : ∀ t ∈ Icc 0 T, q 0 t ≤ 0) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hb : ∀ n t, t ∈ Icc 0 T →
      q (n+1) t ≤ A + q n t / 8 + C * ∫ r in (0:ℝ)..t, q (n+1) r)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    q n t ≤ 4*A*exp (2*C*t) := by
  induction n generalizing t with
  | zero => exact (h₀ t ht).trans (by positivity)
  | succ n ih =>
    apply envelope (hq n) (by positivity) hc _ t ht
    intro u hu
    have he := Real.one_le_exp_iff.mpr (mul_nonneg (by positivity : 0 ≤ 2*C) hu.1)
    refine (hb n u hu).trans (add_le_add_left ?_ _)
    nlinarith [ih u hu,mul_le_mul_of_nonneg_left he ha]

theorem contracting_steps (hq : ∀ n, ContinuousOn (q (n+1)) (Icc 0 T))
    (h₀ : ∀ t ∈ Icc 0 T, q 0 t ≤ A) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hb : ∀ n t, t ∈ Icc 0 T →
      q (n+1) t ≤ q n t / 8 + C * ∫ r in (0:ℝ)..t, q (n+1) r)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    q n t ≤ A * (1/2:ℝ)^(2*n) * exp (2*C*t) := by
  induction n generalizing t with
  | zero =>
    rw [mul_zero,pow_zero,mul_one]
    exact (h₀ t ht).trans (le_mul_of_one_le_right ha
      (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) ht.1)))
  | succ n ih =>
    apply envelope (hq n) (by positivity) hc _ t ht
    intro u hu
    refine (hb n u hu).trans (add_le_add_left ?_ _)
    rw [Nat.mul_succ,pow_add]
    linarith [ih u hu]

end SingleControl.Cone.Rough
