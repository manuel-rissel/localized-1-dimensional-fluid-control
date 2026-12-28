module

public import Planar.WallEvolution.Segment

/-! # Constant forcing on short intervals -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

/-- Passing from a uniform short-interval estimate to the fixed interval. -/
theorem accumulate {Z : Type*} [PseudoMetricSpace Z] {f : ℝ → Z} (hs : s ≤ S)
    {M d : ℝ} (hd : 0 < d)
    (h : ∀ b c : ℝ, s ≤ b → b < c → c ≤ S → c-b ≤ d → dist (f b) (f c) ≤ M*(c-b)) :
    dist (f s) (f S) ≤ M*(S-s) := by
  have h₁ (n : ℕ) (c : ℝ) (hc : c ∈ Icc s S) (hn : c-s ≤ n*d) :
      dist (f s) (f c) ≤ M*(c-s) := by
    induction n generalizing c with
    | zero =>
      have he : s = c := by
        rw [Nat.cast_zero,zero_mul] at hn
        exact le_antisymm hc.1 (sub_nonpos.mp hn)
      rw [he,dist_self,sub_self,mul_zero]
    | succ n ih =>
      by_cases he : s = c
      · rw [he,dist_self,sub_self,mul_zero]
      let b := max s (c-d)
      have hb : b < c := max_lt (lt_of_le_of_ne hc.1 he) (sub_lt_self _ hd)
      have hsb : s ≤ b := le_max_left _ _
      have h₁ := ih b ⟨hsb,hb.le.trans hc.2⟩ (by
        rw [Nat.cast_succ] at hn
        rw [sub_le_iff_le_add]
        apply max_le
        · exact le_add_of_nonneg_left (by positivity)
        linarith)
      have h₂ := h b c hsb hb hc.2 (by linarith [show c-d ≤ b from le_max_right _ _])
      exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  obtain ⟨n,hn⟩ := exists_nat_gt ((S-s)/d)
  exact h₁ n S (right_mem_Icc.mpr hs) ((div_lt_iff₀ hd).mp hn).le

def remove (P : Motion Ω) (D : Data Ω) (b : ℝ) : Motion Ω where
  q t := P.q t + (b-t) • D
  r t := P.r t - D.1
  cont := P.cont.add ((continuous_const.sub continuous_id).smul continuous_const)
  slope := P.slope.sub continuous_const
  deriv t := by
    have h := (P.deriv t).add (((hasDerivAt_id' t).const_sub b).smul_const D.1)
    rw [neg_one_smul,← sub_eq_add_neg] at h
    exact h

theorem remove_defect (Y P : Motion Ω) (D : Data Ω) (b t : ℝ) :
    defect 0 (Y.q t) ((remove P D b).q t) ((remove P D b).r t) =
    (defect 0 (Y.q t) (P.q t) (P.r t) + D.1) + (t-b) • linearized (Y.q t) D := by
  change defect 0 (Y.q t) (P.q t + (b-t) • D) (P.r t - D.1) = _
  rw [← add_zero (P.r t - D.1),← (show (b-t) • (0 : Scalar Ω) = 0 from smul_zero _),defect_add_smul,
    defect_zero,defect_zero,defect_zero,sub_zero,smul_neg,← neg_smul,neg_sub]
  abel

/-- Subtract the first-order contribution of the constant force.
The unforced error can be kept below twice the original tolerance
on all sufficiently short subintervals. -/
theorem corrected (hD : D ∈ valid dom) (hε : 0 < ε)
    (hp : ∀ r ∈ Icc s S, P.q r ∈ valid dom ∧
      ‖defect 0 (Y.q r) (P.q r) (P.r r) + D.1‖ < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ b c : ℝ, s ≤ b → b < c → c ≤ S → c-b ≤ d →
      Approx dom Y b c (remove P D b) (ε+ε) := by
  have hc : Continuous (fun r => linearized (Y.q r) D) :=
    (Y.cont.snd.snd.fst.clm_apply continuous_const).add (D.2.2.1.continuous.comp Y.cont.fst)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := s) (b := S)).exists_bound_of_continuousOn hc.continuousOn
  let M := |A|+1
  have hm : 0 < M := by unfold M; positivity
  refine ⟨ε/M,div_pos hε hm,?_⟩
  intro b c hb hbc hc hd r hr
  have hi := Icc_subset_Icc hb hc hr
  have he := hp r hi
  refine ⟨(valid dom).add_mem he.1 ((valid dom).smul_mem _ hD),?_⟩
  rw [remove_defect]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le he.2 ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.1)]
  have hM : A ≤ M := (le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_left ((hA r hi).trans hM) (sub_nonneg.mpr hr.1)).trans
    ((le_div_iff₀ hm).mp ((sub_le_sub_right hr.2 b).trans hd))

end Planar.Interior.WallEvolution
