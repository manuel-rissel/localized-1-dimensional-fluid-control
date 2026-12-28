module
public import SingleControl.PacketCutSep

/-! # Probe itineraries and all partial translations on both orientations -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set

variable {J P : Type} [Fintype P]

/-- Enumerate the same probe indices, in the same order, for all branches and levels. -/
def Probe (BV : P → J → ℝ → ℝ × ℝ) (b : P → ℝ) (j : J) (t : ℝ) : List (ℝ × ℝ) :=
  Finset.univ.toList.map fun p => b p • BV p j t

def undo (L : List (ℝ × ℝ)) := L.reverse.map Neg.neg

/-- The final displacement or a point anywhere in a single leg following a prefix. -/
def Partial (L : List (ℝ × ℝ)) (v : ℝ × ℝ) : Prop :=
  v = L.sum ∨ ∃ pre u post s, L = pre ++ u :: post ∧ s ∈ Icc (0:ℝ) 1 ∧ v = pre.sum + s • u

theorem probe_sum (BV : P → J → ℝ → ℝ × ℝ) (b : P → ℝ) (j : J) (t : ℝ) :
    (Probe BV b j t).sum = ∑ p, b p • BV p j t :=
  Finset.sum_map_toList _ _

theorem undo_sum (L : List (ℝ × ℝ)) : (undo L).sum = -L.sum := by
  induction L with
  | nil => simp [undo]
  | cons x L ih =>
    simp only [undo, List.reverse_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show (L.reverse.map Neg.neg).sum = -L.sum from ih,neg_add_rev]

theorem partial_zero (L : List (ℝ × ℝ)) : Partial L 0 := by
  cases L with
  | nil => exact Or.inl rfl
  | cons u post =>
    exact Or.inr ⟨[],u,post,0,rfl,⟨le_rfl,zero_le_one⟩,by simp⟩

theorem partial_undo {L : List (ℝ × ℝ)} {v : ℝ × ℝ} (hv : Partial L v) :
    Partial (undo L) (v - L.sum) := by
  rcases hv with rfl | ⟨pre,u,post,s,rfl,hs,rfl⟩
  · simpa using partial_zero (undo L)
  · refine Or.inr ⟨undo post,-u,undo pre,1-s,?_,⟨by linarith [hs.2], by linarith [hs.1]⟩,?_⟩
    · simp [undo]
    · rw [undo_sum,List.sum_append,List.sum_cons,sub_smul,one_smul,smul_neg]
      abel

theorem undo_undo (L : List (ℝ × ℝ)) : undo (undo L) = L := by
  simp [undo,List.map_reverse]

private theorem list_nonneg (L : List (ℝ × ℝ)) :
    0 ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons x L ih => exact add_nonneg (norm_nonneg x) ih

private theorem list_triangle (L : List (ℝ × ℝ)) :
    ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons x L ih => exact (norm_add_le x L.sum).trans (add_le_add le_rfl ih)

theorem Partial.bound {L : List (ℝ × ℝ)} {v : ℝ × ℝ} (hv : Partial L v) :
    ‖v‖ ≤ (L.map norm).sum := by
  rcases hv with rfl | ⟨pre,u,post,s,rfl,hs,rfl⟩
  · exact list_triangle _
  · rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add (list_triangle _) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
      (le_add_of_nonneg_right (list_nonneg _))

theorem probe_bound {BV : P → J → ℝ → ℝ × ℝ} {b : P → ℝ} {j : J} {t d : ℝ}
    {v : ℝ × ℝ} (hb : ∀ p, 0 ≤ b p) (h : (∑ p, b p * ‖BV p j t‖) < d / 128)
    (hv : Partial (Probe BV b j t) v ∨ Partial (undo (Probe BV b j t)) v) :
    ‖v‖ < d / 128 := by
  have he : ((Probe BV b j t).map norm).sum < d / 128 := by
    simpa only [Probe,List.map_map,Function.comp_def,Finset.sum_map_toList,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb _)] using h
  rcases hv with hv | hv
  · exact hv.bound.trans_lt he
  · exact hv.bound.trans_lt (by
      simpa only [undo,List.map_map,Function.comp_def,norm_neg,List.map_reverse,
        List.sum_reverse] using he)

end SingleControl.PacketCut
