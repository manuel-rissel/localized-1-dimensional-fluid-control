module
public import SingleControl.JointExtensionLocal

/-! # A finite partition separating disjoint compact time supports -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}

open SingleControl.Mesh SingleControl.Cone.Passive
variable {d : ℝ}


inductive Partition (E F : Set ℝ) : ℝ → ℝ → Finset ℝ → Prop where
  | one {a b : ℝ} (hab : a < b) (he : Disjoint (Icc a b) E ∨ Disjoint (Icc a b) F) :
      Partition E F a b ∅
  | split {a b d : ℝ} {R Q : Finset ℝ} (ha : a < b) (hb : b < d) (he : b ∉ E) (hf : b ∉ F)
      (hl : Partition E F a b R) (hr : Partition E F b d Q) :
      Partition E F a d (insert b (R ∪ Q))

variable {E F : Set ℝ} {r : ℝ}

private theorem first_cut (h : ∀ x ∈ E, ∀ y ∈ F, r ≤ |x-y|)
    (hr : 0 < r) {x y : ℝ} (hx : x ∈ Icc a b ∩ E) (hy : y ∈ Icc a b ∩ F)
    (hl : x ≤ y) (hm : ∀ t ∈ Icc a b ∩ F, y ≤ t) :
    ∃ s ∈ Ioo a b, a + r/2 ≤ s ∧ s ∉ E ∧ s ∉ F ∧ Disjoint (Icc a s) F := by
  have hd := h x hx.2 y hy.2
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hd
  have hs : y-r/2 ∈ Ioo a b := ⟨by linarith [hx.1.1],by linarith [hy.1.2]⟩
  have hf : Disjoint (Icc a (y-r/2)) F := by
    rw [disjoint_left]
    intro t ht ht'
    have hu := hm t ⟨⟨ht.1,ht.2.trans hs.2.le⟩,ht'⟩
    linarith [ht.2]
  refine ⟨_,hs,by linarith [hx.1.1],?_,disjoint_left.mp hf (right_mem_Icc.mpr hs.1.le),hf⟩
  intro he
  have hm' := h _ he _ hy.2
  rw [abs_of_nonpos (by linarith : y-r/2-y ≤ 0)] at hm'
  linarith

private theorem finite_partition (hc : IsCompact E) (hd : IsCompact F) (hr : 0 < r)
    (h : ∀ x ∈ E, ∀ y ∈ F, r ≤ |x-y|) (hab : a < b)
    (m : ℕ) (hm : b-a ≤ m*(r/2)) : ∃ S, Partition E F a b S := by
  induction m generalizing a with
  | zero => simp only [Nat.cast_zero,zero_mul] at hm; linarith
  | succ m ih =>
    by_cases he : Disjoint (Icc a b) E
    · exact ⟨_,.one hab (.inl he)⟩
    by_cases hf : Disjoint (Icc a b) F
    · exact ⟨_,.one hab (.inr hf)⟩
    obtain ⟨x,hx,hx'⟩ := (isCompact_Icc.inter hc).exists_isMinOn
      (not_disjoint_iff_nonempty_inter.mp he) continuous_id.continuousOn
    obtain ⟨y,hy,hy'⟩ := (isCompact_Icc.inter hd).exists_isMinOn
      (not_disjoint_iff_nonempty_inter.mp hf) continuous_id.continuousOn
    rw [Nat.cast_succ] at hm
    rcases le_total x y with hl | hl
    · obtain ⟨s,hs,hs',hE,hF,hD⟩ := first_cut h hr hx hy hl (fun _ h => hy' h)
      obtain ⟨R,hR⟩ := ih hs.2 (by linarith)
      exact ⟨_,.split hs.1 hs.2 hE hF (.one hs.1 (.inr hD)) hR⟩
    · have h' : ∀ y ∈ F, ∀ x ∈ E, r ≤ |y-x| := by
        intro y hy x hx
        rw [abs_sub_comm]
        exact h x hx y hy
      obtain ⟨s,hs,hs',hF,hE,hD⟩ := first_cut h' hr hy hx hl (fun _ h => hx' h)
      obtain ⟨R,hR⟩ := ih hs.2 (by linarith)
      exact ⟨_,.split hs.1 hs.2 hE hF (.one hs.1 (.inl hD)) hR⟩

theorem partition (hc : IsCompact E) (hd : IsCompact F) (h : Disjoint E F)
    (hab : a < b) : ∃ S, Partition E F a b S := by
  obtain ⟨r,hr,hs⟩ := hc.exists_thickening_subset_open hd.isClosed.isOpen_compl
    (fun _ hx => disjoint_left.mp h hx)
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/(r/2))
  refine finite_partition hc hd hr ?_ hab m ((div_lt_iff₀ (half_pos hr)).mp hm).le
  intro x hx y hy
  by_contra! hh
  exact hs (Metric.mem_thickening_iff.mpr ⟨x,hx,by rw [Real.dist_eq,abs_sub_comm]; exact hh⟩) hy

theorem Partition.avoid {Q : Finset ℝ} (h : Partition E F a b Q) :
    Disjoint (Q : Set ℝ) (E ∪ F) := by
  induction h with
  | one => simp
  | @split a b d R Q ha hb he hf hl hr ih ih' =>
    rw [Finset.coe_insert,Finset.coe_union]
    exact disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr (not_or.mpr ⟨he,hf⟩),
      disjoint_union_left.mpr ⟨ih,ih'⟩⟩


theorem Partition.simulate [CompactSpace L] [T2Space L]
    {Q : Finset ℝ} (ht : Partition E F a b Q)
    {j : Fin n} (hj : j ∉ S) (hl : Attains dom Y φ w P {j}) (hr : Attains dom Y φ w P S)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hg : ListSignal w A (insert j S) P D G)
    (hA : Cone.Background T T I A) (hD : ∀ j, Cone.Background T T I (D j))
    (he : ∀ y t, t ∉ E → D j y t = 0)
    (hf : ∀ i ∈ S, ∀ y t, t ∉ F → D i y t = 0)
    (ha : 0 ≤ a) (hb : b ≤ T) (hi : a ∉ I) (hk : b ∉ I)
    (hQ : Disjoint I (Q : Set ℝ)) :
    Simulates dom Y φ a b A G := by
  induction ht with
  | one hab h =>
    rcases h with h|h
    · refine one_segment hr hY hφ hg hA hD ha hab hb hi hk ?_
      intro y t ht
      rw [Finset.sum_insert hj,he y t (disjoint_left.mp h ht),zero_smul,zero_add]
    · refine one_segment hl hY hφ hg hA hD ha hab hb hi hk ?_
      intro y t ht
      rw [Finset.sum_insert hj,Finset.sum_singleton,Finset.sum_eq_zero
        (s := S) (fun i h' => by rw [hf i h' y t (disjoint_left.mp h ht),zero_smul]),add_zero]
  | @split a b d R Q hab hbd _ _ _ _ ih ih' =>
    rw [Finset.coe_insert,Finset.coe_union,disjoint_insert_right,disjoint_union_right] at hQ
    exact (ih ha (hbd.le.trans hb) hi hQ.1 hQ.2.1).join
      (ih' (ha.trans hab.le) hb hQ.1 hk hQ.2.2) ha hab.le hbd.le

end SingleControl.Reflection.Joint
