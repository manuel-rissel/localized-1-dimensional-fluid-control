module
public import SingleControl.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Completing the transition matrix on a finite grid

The rank-one correction apportions each row's missing mass among
the columns in proportion to their deficits. The total added area
is exactly the original deficit multiplied by the common square area.
-/
@[expose] public noncomputable section
namespace SingleControl.Grid
open Finset

variable {I : Type} [Fintype I] {B : I → I → ℝ}

structure Substochastic (B : I → I → ℝ) : Prop where
  positive : ∀ i j, 0 ≤ B i j
  row : ∀ i, (∑ j, B i j) ≤ 1
  col : ∀ j, (∑ i, B i j) ≤ 1

structure Stochastic (B : I → I → ℝ) : Prop where
  positive : ∀ i j, 0 ≤ B i j
  row : ∀ i, (∑ j, B i j) = 1
  col : ∀ j, (∑ i, B i j) = 1

def rowDef (B : I → I → ℝ) (i : I) := 1 - ∑ j, B i j
def colDef (B : I → I → ℝ) (j : I) := 1 - ∑ i, B i j
def missing (B : I → I → ℝ) := ∑ i, rowDef B i
def fill (B : I → I → ℝ) (i j : I) := B i j + rowDef B i * colDef B j / missing B

theorem missing_eq (B : I → I → ℝ) : missing B = ∑ j, colDef B j := by
  simp only [missing,rowDef,colDef,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := B)]

theorem Substochastic.row_nonneg (h : Substochastic B) (i) : 0 ≤ rowDef B i :=
  sub_nonneg.mpr (h.row i)

theorem Substochastic.col_nonneg (h : Substochastic B) (j) : 0 ≤ colDef B j :=
  sub_nonneg.mpr (h.col j)

theorem Substochastic.le_fill (h : Substochastic B) (i j) : B i j ≤ fill B i j :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (h.row_nonneg i) (h.col_nonneg j))
    (sum_nonneg (fun k _ => h.row_nonneg k)))

theorem Substochastic.complete (h : Substochastic B) : Stochastic (fill B) := by
  classical
  refine ⟨fun i j => (h.positive i j).trans (h.le_fill i j),?_,?_⟩
  · intro i
    simp only [fill,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,← missing_eq]
    by_cases h₀ : missing B = 0
    · have hl : rowDef B i ≤ missing B := single_le_sum (f := rowDef B)
        (fun i _ => h.row_nonneg i) (mem_univ _)
      rw [h₀] at hl ⊢
      simp only [mul_zero,div_zero,add_zero]
      exact (sub_eq_zero.mp (le_antisymm hl (h.row_nonneg i))).symm
    rw [mul_div_cancel_right₀ _ h₀,rowDef]
    ring
  · intro j
    simp only [fill,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,
      ← (show missing B = ∑ i, rowDef B i from rfl)]
    by_cases h₀ : missing B = 0
    · have hl : colDef B j ≤ missing B := by
        rw [missing_eq]
        exact single_le_sum (f := colDef B) (fun j _ => h.col_nonneg j) (mem_univ _)
      rw [h₀] at hl ⊢
      simp only [zero_mul,div_zero,add_zero]
      exact (sub_eq_zero.mp (le_antisymm hl (h.col_nonneg j))).symm
    rw [mul_comm (missing B),mul_div_cancel_right₀ _ h₀,colDef]
    ring

theorem Substochastic.added (h : Substochastic B) (v : ℝ) :
    v * (∑ i, ∑ j, (fill B i j - B i j)) = v * missing B := by
  simp only [Finset.sum_sub_distrib,h.complete.row,missing,rowDef]

end SingleControl.Grid
