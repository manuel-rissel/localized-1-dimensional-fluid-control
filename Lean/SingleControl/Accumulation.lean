module
public import SingleControl.Core
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Accumulation of local flow errors inside a tube -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Real

def budget (K τ η : ℝ) (n : ℕ) := (n:ℝ) * τ * η * exp (n*τ*K)

variable {K τ η T : ℝ} {n : ℕ}

theorem budget_mono (hK : 0 ≤ K) (ht : 0 ≤ τ) (he : 0 ≤ η) {i j : ℕ} (h : i ≤ j) :
    budget K τ η i ≤ budget K τ η j := by
  unfold budget
  gcongr

theorem budget_step (hK : 0 ≤ K) (ht : 0 ≤ τ) (he : 0 ≤ η) (i : ℕ) :
    (1 + τ*K) * budget K τ η i + τ*η ≤ budget K τ η (i+1) := by
  have h₁ : 1 + τ*K ≤ exp (τ*K) := by linarith [Real.add_one_le_exp (τ*K)]
  have h₂ : 1 ≤ exp (((i:ℝ)+1)*τ*K) := Real.one_le_exp_iff.mpr (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ budget K τ η i by unfold budget; positivity)
  apply (add_le_add h₃ (le_mul_of_one_le_right (show 0 ≤ τ*η by positivity) h₂)).trans_eq
  unfold budget
  rw [Nat.cast_succ,show ((i:ℝ)+1)*τ*K = τ*K + i*τ*K by ring,Real.exp_add]
  ring

theorem accumulation (hK : 0 ≤ K) (ht : 0 ≤ τ) (he : 0 ≤ η)
    {e : ℕ → ℝ} (hz : e 0 = 0)
    (hs : ∀ i < n, e i ≤ 1 → e (i+1) ≤ (1+τ*K)*e i + τ*η)
    (hb : budget K τ η n ≤ 1) : ∀ i ≤ n, e i ≤ budget K τ η i := by
  intro i hi
  induction i with
  | zero => simp [hz,budget]
  | succ i ih =>
    have h := Nat.le_of_lt hi
    have hu := ih h
    have hv := hu.trans ((budget_mono hK ht he h).trans hb)
    exact (hs i hi hv).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left hu (by positivity)) _).trans (budget_step hK ht he i))

end SingleControl.Bracket
