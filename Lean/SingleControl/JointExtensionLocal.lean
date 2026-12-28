module
public import SingleControl.JointExtensionSegment

/-! # Restriction to one piece of the alternating program -/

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


theorem ListSignal.map [CompactSpace L] (hg : ListSignal w A S P D G)
    (dom : Domain Ω Γ) (hY : ProfileLift p Y) (ht : 0 < T)
    (ha : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j)) :
    ∃ R : C(Data Ω T,C(L,Scalar Ω)), ∀ x y,
      Reads dom Y x.1 x.2 (A y) (G y) (R x y) := by
  refine map_of_compacts (R := fun (x : Data Ω T) (z : C(L,Scalar Ω)) =>
    ∀ y, Reads dom Y x.1 x.2 (A y) (G y) (z y)) ?_ ?_
  · intro x u v hu hv
    exact ContinuousMap.ext fun y => (hu y).unique (hv y) hY (ha.valid y).smooth.continuous ht.le
  intro E hc
  let inst : CompactSpace E := isCompact_iff_compactSpace.mp hc
  obtain ⟨Z,hZ⟩ := hg.response dom hY ht ha hd
    ⟨fun i : E => i.val.1,continuous_subtype_val.fst⟩
    ⟨fun i : E => i.val.2,continuous_subtype_val.snd⟩
  exact ⟨Z.curry,fun x y => hZ x y⟩

theorem localize (h : Cone.Background T T I A) (ha : 0 ≤ a)
    (hi : a ∉ I) (hj : a+d ∉ I) :
    Cone.Background d d ((fun t => -a+t) '' (I ∩ Icc a (a+d)))
      (fun y => advance a (crop a (a+d) A y)) ∧
    ∀ y, EqOn (advance a (crop a (a+d) A y)) (fun t => A y (a+t)) (Icc 0 d) := by
  have hs : I ∩ Icc a (a+d) ⊆ Ioo a (a+d) := by
    rintro t ⟨hm,hl,hr⟩
    exact ⟨hl.lt_of_ne (fun e => hi (e.symm ▸ hm)),hr.lt_of_ne (fun e => hj (e ▸ hm))⟩
  refine ⟨advance_background (crop_background h hi hj ha) hs,?_⟩
  intro y t ht
  exact indicator_of_mem (show a+t ∈ Icc a (a+d) from
    ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩) _

theorem restriction {R : Finset (Fin n)} (hg : ListSignal w A R P D G)
    (hA : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j))
    (ha : 0 ≤ a) (ht : a+d ≤ T) (hi : a ∉ I) (hj : a+d ∉ I)
    (he : ∀ y, ∀ t ∈ Icc a (a+d), (∑ j ∈ R, D j y t • P j) = ∑ j ∈ S, D j y t • P j) :
    ∃ (J : Set ℝ) (U : L → ℝ → ℝ) (V : Fin n → L → ℝ → ℝ) (H : C(L,Signals c d)),
      Cone.Background d d J U ∧ (∀ j, Cone.Background d d J (V j)) ∧
      ListSignal w U S P V H ∧ (∀ y, EqOn (U y) (fun t => A y (a+t)) (Icc 0 d)) ∧
      ∀ y, ⇑(H y) =ᵐ[time d] fun t => G y (a+t) := by
  obtain ⟨Z,hZ⟩ := shift_map (BoundaryData c) ha ht
  obtain ⟨hU,hc⟩ := localize hA ha hi hj
  have hv (j : Fin n) := localize (hd j) ha hi hj
  refine ⟨_,_,fun j y => advance a (crop a (a+d) (D j) y),Z.comp G,hU,
    fun j => (hv j).1,?_,hc,fun y => hZ (G y)⟩
  intro y
  filter_upwards [hZ (G y),shift_ae ha ht (hg y),ae_restrict_mem measurableSet_Icc] with t hz hh hm
  have hm' : a+t ∈ Icc a (a+d) := ⟨le_add_of_nonneg_right hm.1,add_le_add_right hm.2 _⟩
  rw [ContinuousMap.comp_apply,hz,hh,hc y hm,he y _ hm']
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => r • P j)
    ((hv j).2 y hm).symm)

theorem one_segment [CompactSpace L] [T2Space L]
    {R : Finset (Fin n)} (h : Attains dom Y φ w P S)
    (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ) (hg : ListSignal w A R P D G)
    (hA : Cone.Background T T I A) (hD : ∀ j, Cone.Background T T I (D j))
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hi : a ∉ I) (hj : b ∉ I)
    (he : ∀ y, ∀ t ∈ Icc a b, (∑ j ∈ R, D j y t • P j) = ∑ j ∈ S, D j y t • P j) :
    Simulates dom Y φ a b A G := by
  have hq : a+(b-a) = b := add_sub_cancel _ _
  have ht' := hq.le.trans ht
  have hd := sub_pos.mpr hab
  obtain ⟨J,U,V,H,hu,hv,hh,hc,hg'⟩ := restriction (S := S) hg hA hD ha ht' hi
    (by rwa [hq]) (by rwa [hq])
  obtain ⟨f,hf⟩ := restrict_drive Ω ha hd.le ht'
  obtain ⟨Z,hZ⟩ := hh.map dom hY hd hu hv
  let W (x : Data Ω T) : Data Ω (b-a) := (x.1,f x.2)
  have hw : Continuous W := continuous_fst.prodMk (f.continuous.comp continuous_snd)
  refine ⟨⟨fun i => Z (W i.1) i.2,continuous_eval.comp
    ((Z.continuous.comp (hw.comp continuous_fst)).prodMk continuous_snd)⟩,?_,?_⟩
  · intro x y
    exact predicts hY (hA.valid y).smooth.continuous ha hab.le ht
      ⟨_,_,hf x.2,hg' y,reads_eq_on (hZ (W x) y) (hc y)⟩
  intro η ε hη hε K _ _ _ X F
  obtain ⟨B,⟨J',hB⟩,hb,hp,hz⟩ := h hd hη hε X (f.comp F) hu hv H hh
  obtain ⟨Q,hQ,Z',hZ'⟩ := actual_response dom hY hφ hd hB X (f.comp F) F (fun k => hf (F k))
  refine ⟨_,budget_of_local ha hab.le (fun y => (hA.valid y).smooth.continuous)
    hB hc hb hp,Z',?_⟩
  intro k y
  have hl := (hZ' k y).2
  rw [hq] at hl
  exact ⟨hl,hz k y (Q y) (hQ y) _ _ (hZ' k y).1 (hZ (W (X k,F k)) y)⟩


end SingleControl.Reflection.Joint
