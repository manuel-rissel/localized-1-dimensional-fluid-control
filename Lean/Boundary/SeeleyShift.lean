module
public import Boundary.SeeleyData
import Mathlib.Tactic.Ring

/-!
# Translating the moments

The moment identities for the positive nodes encode evaluation at zero.
Translation and reflection give evaluation at one for the negative nodes.
-/

@[expose] public section
namespace LocalizedBoundary.Seeley

theorem weights_of_positive {a : ℕ → ℝ} (h : ∀ k : ℕ,
    HasSum (fun n : ℕ => a n * ((2:ℝ)^(n+1))^k) (if k = 0 then 1 else 0)) : Weights a := by
  have mixed (k j : ℕ) : HasSum (fun n : ℕ =>
      a n * ((2:ℝ)^(n+1))^j * (scale n)^k) (if j = 0 then 1 else 0) := by
    induction k generalizing j with
    | zero => simpa using h j
    | succ k ih =>
      have hm := (ih j).sub (ih (j+1))
      simp only [Nat.succ_ne_zero, ite_false, sub_zero] at hm
      refine hm.congr_fun ?_
      intro n
      simp only [scale, pow_succ]
      ring
  intro k
  simpa using mixed k 0

end LocalizedBoundary.Seeley
