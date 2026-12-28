module
public import SingleControl.Slots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Equal-area subsquares approximate a doubly stochastic matrix -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open Finset Filter
open scoped Topology

variable {I : Type} [Fintype I] {B : I → I → ℝ}

private theorem quota {f : I → ℝ} (hf : ∀ j, 0 ≤ f j) (hs : ∑ j, f j = 1) (q : ℕ) :
    ∑ j, ⌊(q:ℝ) * f j⌋₊ ≤ q := by
  have h : (∑ j, (⌊(q:ℝ) * f j⌋₊:ℝ)) ≤ q := by
    exact (sum_le_sum fun j _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (hf j))).trans
      (by rw [← mul_sum,hs,mul_one])
  exact_mod_cast h

variable [DecidableEq I]

theorem quotas (h : Stochastic B) (q : ℕ) :
    ∃ P : Equiv.Perm (I × Fin q), ∀ i j, ⌊(q:ℝ) * B i j⌋₊ ≤ count P i j :=
  route (fun i j => ⌊(q:ℝ) * B i j⌋₊)
    (fun i => quota (h.positive i) (h.row i) q)
    (fun j => quota (fun i => h.positive i j) (h.col j) q)

theorem rounded (h : Stochastic B) {q : ℕ} (hq : 0 < q) :
    ∃ P : Equiv.Perm (I × Fin q), ∀ i j,
      |(count P i j : ℝ) / q - B i j| ≤ (Fintype.card I : ℝ) / q := by
  obtain ⟨P,hp⟩ := quotas h q
  refine ⟨P,fun i j => ?_⟩
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hl (k) : (q:ℝ) * B i k < (count P i k:ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by gcongr; exact hp i k)
  let d k := (count P i k:ℝ) + 1 - (q:ℝ) * B i k
  have hs : ∑ k, d k = (Fintype.card I:ℝ) := by
    simp only [d,sum_sub_distrib,sum_add_distrib,← mul_sum,h.row,← Nat.cast_sum,
      count_sum,Finset.sum_const,card_univ,nsmul_eq_mul]
    ring
  have hu : d j ≤ (Fintype.card I:ℝ) := (single_le_sum
    (f := d) (fun k _ => sub_nonneg.mpr (hl k).le) (mem_univ j)).trans_eq hs
  have hi : (1:ℝ) ≤ Fintype.card I := by
    let : Nonempty I := ⟨i⟩
    exact_mod_cast (Fintype.card_pos (α := I))
  rw [div_sub' hqr.ne',abs_div,abs_of_pos hqr]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) hqr.le
  · linarith [hl j]
  · unfold d at hu
    linarith

end SingleControl.Grid
