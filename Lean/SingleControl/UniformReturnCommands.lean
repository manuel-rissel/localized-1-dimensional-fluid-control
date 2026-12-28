module
public import Planar.Approximation.Signals
public import SingleControl.UniformReturnSpace

/-! Common compact support and continuity in the smooth topology. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set Planar.Approximation
open scoped ContDiff

variable {ι : Type} {a b c s t : ℝ} {u v : ℝ → ι → ℝ → ℝ}

def Commands (a b : ℝ) (u : ℝ → ι → ℝ → ℝ) : Prop :=
  ∃ s t, a < s ∧ s < t ∧ t < b ∧ Signals s t u

theorem Commands.zero (hab : a < b) : Commands a b (0 : ℝ → ι → ℝ → ℝ) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hab
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  refine ⟨s,t,hs,ht,ht',fun _ _ => contDiff_const,fun _ _ => by simp,fun _ n => ?_⟩
  have hh : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
  exact (hh.continuous_iteratedDeriv n (by simp)).comp continuous_snd

theorem Commands.reparam (hu : Commands a b u) (A : C(ℝ,ℝ)) :
    Commands a b (fun α => u (A α)) := by
  obtain ⟨s,t,hs,hst,ht,h⟩ := hu
  refine ⟨s,t,hs,hst,ht,fun α => h.smooth _,fun α => h.support _,fun i n => ?_⟩
  exact (h.joint i n).comp ((A.continuous.comp continuous_fst).prodMk continuous_snd)

theorem Commands.merge (hu : Commands a b u) (hv : Commands b c v) :
    Commands a c (u+v) := by
  obtain ⟨s,t,hs,hst,ht,h⟩ := hu
  obtain ⟨d,r,hd,hdr,hr,h'⟩ := hv
  have htd := ht.trans hd
  refine ⟨s,r,hs,hst.trans (htd.trans hdr),hr,fun α i => (h.smooth α i).add (h'.smooth α i),
    fun α i => (tsupport_add _ _).trans (union_subset
      ((h.support α i).trans (Icc_subset_Icc_right (htd.trans hdr).le))
      ((h'.support α i).trans (Icc_subset_Icc_left (hst.trans htd).le))),fun i n => ?_⟩
  apply ((h.joint i n).add (h'.joint i n)).congr
  intro z
  exact (iteratedDeriv_add (n := n) ((h.smooth z.1 i).of_le (by simp)).contDiffAt
    ((h'.smooth z.1 i).of_le (by simp)).contDiffAt).symm

theorem Commands.left (hv : Commands b c v) (α : ℝ) (i : ι) (ht : t ≤ b) :
    (u+v) α i t = u α i t := by
  obtain ⟨s,r,hs,_,_,h⟩ := hv
  simp only [Pi.add_apply,h.off α i (fun h' => (ht.trans hs.le).not_gt h'.1),add_zero]

theorem Commands.right (hu : Commands a b u) (α : ℝ) (i : ι) (ht : b ≤ t) :
    (u+v) α i t = v α i t := by
  obtain ⟨s,r,_,_,hr,h⟩ := hu
  simp only [Pi.add_apply,h.off α i (fun h' => (hr.le.trans ht).not_gt h'.2),zero_add]

theorem Commands.load [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : Commands a b u) (W : ι → E) (d : ℝ) :
    Continuous (fun z : ℝ × ℝ => ∑ i, u z.1 i (d+z.2) • W i) := by
  obtain ⟨_,_,_,_,_,h⟩ := hu
  exact h.load W d

end SingleControl.UniformReturn
