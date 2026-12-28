module
public import SingleControl.ConeHeatPrefix

/-! # Reduction of compact-family realization to regular initial data -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Cone.Rough
open SingleControl.Reset (Drive Gap)
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {h : Domain Ω Γ} {Y : H Ω} {T a d η ε b : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L] {A : L → ℝ → ℝ}
  {I J : Set ℝ}


def starts {Ω : Set Plane} (X₀ : C(K,X Ω)) : C(K,Solenoidal Ω) :=
  ⟨fun k => start (X₀ k),(start_continuous Ω).comp X₀.continuous⟩

def RegularRealization (h : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∀ {T η ε : ℝ}, 0 < T → 0 < η → 0 < ε →
  ∀ {K L : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
    ∀ (X₀ : C(K,X Ω)) (F : C(K,Drive Ω T)) {I J : Set ℝ} {A : L → ℝ → ℝ},
    Background T T I A → ∀ G D : C(L,Signals c T),
    (∀ k, JointTrace c φ (A k) (G k)) →
    (∀ k, ∀ᵐ t ∂time T, D k t ∈ (Inlet.directions p φ).carrier) →
    IsCompact J → J ⊆ Ioo 0 T → (∀ k, ∀ᵐ t ∂time T, t ∉ J → D k t = 0) →
    ∃ B, JointWall.Realizes h Y φ (starts X₀) F A (G + D) B η ε

private theorem delay_realizes (hY : ProfileLift p Y) (ha : 0 < a) (hd : 0 < d)
    {X₀ : C(K,Solenoidal Ω)} {F : C(K,Drive Ω (a+d))} {Z : C(K,Scalar Ω)}
    {F' : C(K,Drive Ω d)} {G : C(L,Signals c (a+d))} {G' : C(L,Signals c d)}
    (hA : Background (a+d) (a+d) I A) (hi : I ⊆ Ioo a (a+d))
    (hg : ∀ k, ∀ᵐ t ∂time a, G k t = 0)
    (hz : ∀ k, Gap 1 a (F k) (X₀ k) (Z k))
    (hf : ∀ k, ⇑(F' k) =ᵐ[time d] fun t => F k (a+t))
    (hs : ∀ k, ⇑(G' k) =ᵐ[time d] fun t => G k (a+t))
    {B : L → ℝ → ℝ}
    (hr : JointWall.Realizes h Y φ
      (starts ⟨fun k => reconstruction h.curl_bijective (Z k),
        (reconstruction h.curl_bijective).continuous.comp Z.continuous⟩)
      F' (fun k => advance a (A k)) G' B η ε) :
    JointWall.Realizes h Y φ X₀ F A G (fun k => JointWall.delay a (B k)) η ε := by
  obtain ⟨⟨J,hB⟩,he,hp,hu⟩ := hr
  have he' (k) : JointWall.delay a (advance a (A k)) = A k := by
    funext t
    simp only [JointWall.delay,advance,add_sub_cancel]
  have hA' := advance_background hA hi
  have hj := hB.inner
  rw [sub_self] at hj
  have hw := delay_background ha.le hB
  refine ⟨⟨_,hw⟩,?_,?_,?_⟩
  · intro k
    have h₀ := delay_primitive ha.le hA' k (a+d)
    rw [he',add_sub_cancel_left] at h₀
    rw [delay_primitive ha.le hB,add_sub_cancel_left,he,h₀]
  · intro k t
    have h₀ := delay_primitive ha.le hA' k t
    rw [he'] at h₀
    rw [delay_primitive ha.le hB,h₀]
    exact hp _ _
  · intro k y g hg' z q h₁ h₂
    obtain ⟨g',he⟩ := shift_Lp ha.le (le_refl (a+d)) g
    have h₀ : ∀ t ∈ Icc 0 a, JointWall.delay a (B y) t = 0 := by
      intro t ht
      exact Function.notMem_support.mp fun hn => (hj (hB.common y
        (subset_tsupport _ hn))).1.not_ge (sub_nonpos.mpr ht.2)
    have h₀' : ∀ t ∈ Icc 0 a, A y t = 0 := fun t ht =>
      Function.notMem_support.mp fun hn => (hi (hA.common y (subset_tsupport _ hn))).1.not_ge ht.2
    have h₃ : advance a (JointWall.delay a (B y)) = B y := by
      funext t
      simp only [advance,JointWall.delay,add_sub_cancel_left]
    have h₄ := shift_read hY ha rfl (hw.valid y).smooth.continuous h₀
      (prefix_joint (le_add_of_nonneg_right hd.le) hg' h₀) (hf k) he hd.le (hz k) h₁
    have h₅ := advance_trace ha.le le_rfl hg' he
    rw [h₃] at h₄ h₅
    exact hu k y g' h₅ z q h₄
      (shift_read hY ha rfl (hA.valid y).smooth.continuous h₀' (hg y) (hf k) (hs y) hd.le (hz k) h₂)


theorem RegularRealization.shift (hr : RegularRealization h p Y φ)
    (hY : ProfileLift p Y) (ha : 0 < a) (hd : 0 < d) (hη : 0 < η) (hε : 0 < ε)
    [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L]
    (X₀ : C(K,Solenoidal Ω)) (F : C(K,Drive Ω (a+d)))
    (hA : Background (a+d) (a+d) I A) (hi : I ⊆ Ioo a (a+d))
    (G D : C(L,Signals c (a+d))) (hG : ∀ k, JointTrace c φ (A k) (G k))
    (hD : ∀ k, ∀ᵐ t ∂time (a+d), D k t ∈ (Inlet.directions p φ).carrier)
    (hc : IsCompact J) (hj : J ⊆ Ioo a (a+d))
    (hoff : ∀ k, ∀ᵐ t ∂time (a+d), t ∉ J → D k t = 0) :
    ∃ B, JointWall.Realizes h Y φ X₀ F A (G+D) B η ε := by
  have hat : a ≤ a+d := le_add_of_nonneg_right hd.le
  obtain ⟨Z,hZ⟩ := initial_family h ha hat X₀ F
  let W : C(K,X Ω) := ⟨fun k => reconstruction h.curl_bijective (Z k),
    (reconstruction h.curl_bijective).continuous.comp Z.continuous⟩
  obtain ⟨F',hf⟩ := JointWall.joint_drive ha.le hd.le (le_refl (a+d)) F
  obtain ⟨S,hS⟩ := shift_map (Rough.BoundaryData c) ha.le (le_refl (a+d))
  let J' := (fun t => -a+t) '' J
  have hj' : J' ⊆ Ioo 0 d := by
    rintro _ ⟨t,ht,rfl⟩
    constructor <;> linarith [(hj ht).1,(hj ht).2]
  have hm (k) : ∀ᵐ t ∂time d, S (D k) t ∈ (Inlet.directions p φ).carrier := by
    filter_upwards [hS (D k),shift_ae ha.le (le_refl (a+d)) (hD k)] with t ht hv
    rwa [ht]
  have hn (k) : ∀ᵐ t ∂time d, t ∉ J' → S (D k) t = 0 := by
    filter_upwards [hS (D k),shift_ae ha.le (le_refl (a+d)) (hoff k)] with t ht hv
    exact fun hs => ht.trans (hv fun hm => hs ⟨_,hm,neg_add_cancel_left _ _⟩)
  obtain ⟨B,hB⟩ := hr hd hη hε W F' (advance_background hA hi) (S.comp G) (S.comp D)
    (fun k => advance_trace ha.le le_rfl (hG k) (hS _))
    hm (hc.image (continuous_const.add continuous_id)) hj' hn
  refine ⟨_,delay_realizes hY ha hd hA hi ?_ hZ hf ?_ hB⟩
  · intro k
    have h₀ : ∀ t ∈ Icc 0 a, A k t = 0 := fun t ht =>
      Function.notMem_support.mp fun hu => (hi (hA.common k (subset_tsupport _ hu))).1.not_ge ht.2
    have hsub : Icc 0 a ⊆ Icc 0 (a+d) := Icc_subset_Icc_right hat
    filter_upwards [ae_restrict_mem measurableSet_Icc,prefix_joint hat (hG k) h₀,
      ae_restrict_of_ae_restrict_of_subset hsub (hoff k),
      ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add (G k) (D k))]
      with t ht hg hd he
    exact he.trans (by rw [Pi.add_apply,hg,hd (fun hi => (hj hi).1.not_ge ht.2),add_zero])
  · exact fun k => shift_add ha.le le_rfl (hS (G k)) (hS (D k))


theorem RegularRealization.realization (hr : RegularRealization h p Y φ)
    (hY : ProfileLift p Y) : JointWall.ConeRealization h p Y φ := by
  intro T η ε hT hη hε K L _ _ _ _ _ _ X₀ F I J A hA G D hG hD hc hi hoff
  have hj := hA.inner
  rw [sub_self] at hj
  obtain ⟨a,b,ha,hab,hb,hj⟩ := compact_window hT (hA.compact.union hc) (union_subset hj hi)
  have hlt := hab.trans hb
  have hu := hr.shift (K := K) (L := L) (I := I) (A := A) (J := J) (a := a) (d := T-a) hY ha (sub_pos.mpr hlt) hη hε
  rw [add_sub_cancel] at hu
  exact hu X₀ F hA ((subset_union_left.trans hj).trans (Ioo_subset_Ioo_right hb.le))
    G D hG hD hc ((subset_union_right.trans hj).trans (Ioo_subset_Ioo_right hb.le)) hoff

end SingleControl.Cone.Passive
