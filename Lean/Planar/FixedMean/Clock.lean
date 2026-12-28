module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ContinuousControls.Reach

/-! # The actual control interval in the availability condition

The absolute controls and the elapsed-time controls are translates of
each other. Translation preserves all parameter-dependent jets and the
common compact support strictly inside the open interval. The force on
the elapsed clock is the original total force evaluated at a+r.
-/

@[expose] public noncomputable section
namespace Planar.FixedMean
open Set Filter ControlFoundations ControlFoundations.Registry
open Planar.ContinuousControls (Reach)
open Planar.FiniteControls (total translate)
open Planar.Approximation (SignalsOn)
open scoped ContDiff Topology
attribute [local irreducible] FlowAnalysis.TorusSobolev.HasOrder
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {K : Type} [TopologicalSpace K]
  {G : ι → C(Torus,Plane)} {ν T a b : ℝ} {f : ℝ → L2} {u w : K → L2}

/-- Write the coefficients on the original time axis, with one compact
support set for every parameter and every component. -/
theorem absolute_signals (T : ℝ) (h : Reach G ν f a b u w) :
    ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
      (∃ B : Set ℝ, IsCompact B ∧ B ⊆ Ioo a b ∧ ∀ p i, tsupport (α p i) ⊆ B) ∧
      ∀ p, ∃ v, Solution ν (b-a) (u p) (fun r => total f G (α p) (a+r)) v ∧ v (b-a) = w p := by
  obtain ⟨_,c,hc,⟨J,hJ,hj,hc'⟩,hj',hv⟩ := h
  let α := fun p => translate a (c p)
  let B := (fun t => a+t) '' J
  have hi : B ⊆ Ioo a b := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨lt_add_of_pos_right _ (hj ht).1,by linarith [(hj ht).2]⟩
  have hs (p : K) (i : ι) : tsupport (α p i) ⊆ B := by
    intro t ht
    exact ⟨t-a,hc' p i (tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) ht),
      add_sub_cancel _ _⟩
  refine ⟨α,⟨fun p i => (hc p i).1.comp (contDiff_id.sub contDiff_const),
    fun p i => (hs p i).trans (hi.trans Ioo_subset_Icc_self),?_⟩,
    ⟨B,hJ.image (continuous_const.add continuous_id),hi,hs⟩,?_⟩
  · intro i n
    let F : C(K × Icc (0:ℝ) T,ℝ) :=
      ⟨fun z => iteratedDeriv n (c z.1 i) (z.2.val-a),
        (hj' i n).comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
    refine ⟨F.curry,fun p t => ?_⟩
    change iteratedDeriv n (c p i) (t.val-a) = iteratedDeriv n (fun r => c p i (r-a)) t.val
    rw [iteratedDeriv_comp_sub_const]
  · intro p
    have he : (fun r => total f G (α p) (a+r)) = total (fun r => f (a+r)) G (c p) := by
      funext r
      simp [total,α,translate]
    rw [he]
    exact hv p

omit [Fintype ι] in
/-- When the support is interior to (a,b), smooth dependence on [0,T]
extends to the line even for a = 0 or b = T. -/
theorem joint_of_interior {α : K → ι → ℝ → ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (h : SignalsOn T a b α) {B : Set ℝ} (hc : IsCompact B) (hi : B ⊆ Ioo a b)
    (hs : ∀ p i, tsupport (α p i) ⊆ B) (i : ι) (n : ℕ) :
    Continuous (fun z : K × ℝ => iteratedDeriv n (α z.1 i) z.2) := by
  by_cases hn : B.Nonempty
  · obtain ⟨l,hl,hmin⟩ := hc.exists_isLeast hn
    obtain ⟨r,hr,hmax⟩ := hc.exists_isGreatest hn
    have h' : SignalsOn T l r α :=
      ⟨h.smooth,fun p i t ht => ⟨hmin (hs p i ht),hmax (hs p i ht)⟩,h.continuous⟩
    exact (h'.extend (ha.trans_lt (hi hl).1) ((hi hr).2.trans_le hb)).joint i n
  · have hz (p : K) : α p i = 0 := by
      ext t
      exact image_eq_zero_of_notMem_tsupport fun ht => hn ⟨t,hs p i ht⟩
    simp only [hz]
    exact ((show ContDiff ℝ ∞ (0 : ℝ → ℝ) from contDiff_const).continuous_iteratedDeriv n (by simp)).comp continuous_snd

/-- Equivalence with a family of controls on the absolute clock. -/
theorem reach_iff_signals (ha : 0 ≤ a) (hb : b ≤ T) :
    Reach G ν f a b u w ↔ a ≤ b ∧
      ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
        (∃ B : Set ℝ, IsCompact B ∧ B ⊆ Ioo a b ∧ ∀ p i, tsupport (α p i) ⊆ B) ∧
        ∀ p, ∃ v, Solution ν (b-a) (u p) (fun r => total f G (α p) (a+r)) v ∧ v (b-a) = w p := by
  refine ⟨fun h => ⟨h.1,absolute_signals T h⟩,?_⟩
  rintro ⟨hab,α,hα,⟨B,hB,hi,hs⟩,hv⟩
  let c := fun p i r => α p i (a+r)
  let J := (fun t => t-a) '' B
  have hJ : IsCompact J := hB.image (continuous_id.sub continuous_const)
  have hj : J ⊆ Ioo 0 (b-a) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨sub_pos.mpr (hi ht).1,sub_lt_sub_right (hi ht).2 _⟩
  have hc (p : K) (i : ι) : tsupport (c p i) ⊆ J := by
    intro t ht
    exact ⟨a+t,hs p i (tsupport_comp_subset_preimage _ (continuous_const.add continuous_id) ht),
      add_sub_cancel_left _ _⟩
  refine ⟨hab,c,fun p i => ⟨(hα.smooth p i).comp (contDiff_const.add contDiff_id),
    hJ.of_isClosed_subset (isClosed_tsupport _) (hc p i),(hc p i).trans hj⟩,
    ⟨J,hJ,hj,hc⟩,?_,hv⟩
  intro i n
  simp only [c,iteratedDeriv_comp_const_add]
  exact (joint_of_interior ha hb hα hB hi hs i n).comp
    (continuous_fst.prodMk (continuous_const.add continuous_snd))

/-- The time-translated energy solution, with both endpoint values read
on the original interval. -/
theorem reach_iff_absolute (ha : 0 ≤ a) (hb : b ≤ T) :
    Reach G ν f a b u w ↔ a ≤ b ∧
      ∃ α : K → ι → ℝ → ℝ, SignalsOn T a b α ∧
        (∃ B : Set ℝ, IsCompact B ∧ B ⊆ Ioo a b ∧ ∀ p i, tsupport (α p i) ⊆ B) ∧
        ∀ p, ∃ v : ℝ → L2, v a = u p ∧ v b = w p ∧
          Solution ν (b-a) (u p) (fun r => total f G (α p) (a+r)) (fun r => v (a+r)) := by
  rw [reach_iff_signals ha hb]
  constructor
  · rintro ⟨hab,α,hα,hs,h⟩
    refine ⟨hab,α,hα,hs,fun p => ?_⟩
    obtain ⟨v,hv,he⟩ := h p
    refine ⟨fun t => v (t-a),by simpa only [sub_self] using hv.initial,he,?_⟩
    simp only [add_sub_cancel_left]
    exact hv
  · rintro ⟨hab,α,hα,hs,h⟩
    refine ⟨hab,α,hα,hs,fun p => ?_⟩
    obtain ⟨v,_,he,hv⟩ := h p
    exact ⟨_,hv,by simpa only [add_sub_cancel] using he⟩

end Planar.FixedMean
