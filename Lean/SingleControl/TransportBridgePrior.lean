module
public import SingleControl.TransportBridgeFinish

/-! # Compact families of preceding smooth controls and terminal values -/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

variable {Q : Scalar Ω →L[ℝ] Scalar Ω} [CompactSpace K] [T2Space K]
  {B : K → ℝ → ℝ} {J : Set ℝ}

/-- A compact family of smooth preceding controls with a common free tail. -/
structure Prior (T a : ℝ) (B : K → ℝ → ℝ) : Prop where
  background : ∃ J, Cone.Background T T J B
  off : ∀ k t, a < t → B k t = 0

omit [CompactSpace K] [T2Space K] in
theorem Prior.restrict (h : Prior T a B) (hab : a < b) :
    ∃ J, Cone.Background b b J B := by
  obtain ⟨J,hB⟩ := h.background
  refine ⟨J ∩ Iic a,JointWall.background (fun k => (hB.valid k).smooth)
    (hB.compact.inter_right isClosed_Iic) ?_ ?_ hB.joint⟩
  · have hi := hB.inner
    rw [sub_self] at hi
    exact fun _ ht => ⟨(hi ht.1).1,lt_of_le_of_lt ht.2 hab⟩
  intro k
  refine subset_inter (hB.common k) (closure_minimal ?_ isClosed_Iic)
  exact fun t ht => le_of_not_gt (fun h' => ht (h.off k t h'))

omit [CompactSpace K] [T2Space K] in
theorem Prior.zero (h : Prior T a B) (hab : a < b) (k : K) (t : ℝ) (ht : b ≤ t) :
    B k t = 0 := h.off k t (hab.trans_le ht)

omit [T2Space K] in
theorem Prior.initial (h : Prior T a B) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) :
    ∃ W : C(K,Scalar Ω), ∀ k, Acts dom c Y φ 0 b (F k) (B k) (X k) (W k) := by
  obtain ⟨J,hB⟩ := h.restrict hab
  have hb' := ha.trans_lt hab
  obtain ⟨f,hf⟩ := joint_drive (a := 0) le_rfl hb'.le (by rw [zero_add]; exact hb.le) F
  obtain ⟨G,hG,Z,hZ⟩ := coupled_response dom hY hφ hb' hB X f
  refine ⟨⟨fun k => Z (k,k),Z.continuous.comp (continuous_id.prodMk continuous_id)⟩,?_⟩
  intro k
  have hh := (hZ k k).acts (a := 0) (F := ⇑(F k)) (β := B k) hY
    (hB.valid k).smooth.continuous hb' (hG k) (hf k) (fun _ => by rw [zero_add])
  rw [zero_add] at hh
  exact hh

omit [T2Space K] in
theorem free_parameters (dom : Domain Ω Γ) (hb : 0 < b) (ht : b < T)
    (W : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ V : C(K,Scalar Ω),
      (∀ k, Acts dom c Y φ b T (F k) 0 (recover dom (W k)) (V k)) ∧
      ∀ γ > 0, ∀ δ > 0, ∃ t ∈ Ioo (max b (T-δ)) T, ∃ U : C(K,Scalar Ω),
        ∀ k, Acts dom c Y φ b t (F k) 0 (recover dom (W k)) (U k) ∧ ‖U k-V k‖ < γ := by
  have hd := sub_pos.mpr ht
  obtain ⟨f,hf⟩ := joint_drive hb.le hd.le (add_sub_cancel b T).le F
  let P : C(K,Data Ω (T-b)) :=
    ⟨fun k => (recover dom (W k),f k),
      ((recover dom).continuous.comp W.continuous).prodMk f.continuous⟩
  obtain ⟨S,hS⟩ := initial_continuous dom zero_lt_one hd le_rfl
  refine ⟨S.comp P,?_,?_⟩
  · intro k
    have hg := free_acts dom c Y φ (F := F k) hd (gap_force (hS (P k)) (hf k))
    rw [add_sub_cancel] at hg
    exact hg
  intro γ hγ δ hδ
  have he := Cut.free_early dom zero_lt_one hd hγ (isCompact_range P.continuous) hS
  obtain ⟨r,hr,hr'⟩ := (he.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min hd hδ)))).exists
  obtain ⟨hrd,hrδ⟩ := lt_min_iff.mp hr'.2
  have hr₀ : 0 < r := hr'.1
  have hrd' := sub_pos.mpr hrd
  obtain ⟨U,hU⟩ := initial_continuous dom zero_lt_one hrd' (sub_le_self _ hr₀.le)
  refine ⟨T-r,⟨max_lt (by linarith only [hrd]) (by linarith only [hrδ]),sub_lt_self _ hr₀⟩,
    U.comp P,?_⟩
  intro k
  refine ⟨?_,hr _ (mem_range_self k) _ (hU (P k))⟩
  have hf' := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc_right (sub_le_self _ hr₀.le)) (hf k)
  have hg := free_acts dom c Y φ (F := F k) hrd' (gap_force (hU (P k)) hf')
  rw [show b+(T-b-r)=T-r by linarith only] at hg
  exact hg

end SingleControl.TransportBridge
