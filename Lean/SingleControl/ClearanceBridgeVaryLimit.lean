module
public import SingleControl.ClearanceBridgeVaryWeighted

/-! # Uniform stability of moving terminal passages under backward map errors -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.ClearanceBridge.Playback (Cycles)

theorem sample_estimate (dom : Domain Ω Γ) {δ M L : ℝ} {l v : Cut.Passage Ω}
    (hδ : 0 < δ) (h : l.active = v.active)
    (hh : ∀ x ∈ l.active, dist (l.back x) (v.back x) ≤ δ)
    {Q : Set Plane} {f : Plane → ℝ} {z : Scalar Ω}
    (hz : ⇑z =ᵐ[volume.restrict Ω] f) (hs : Sample Q f M L) :
    ‖l.operator dom.isOpen z - v.operator dom.isOpen z‖ ≤ (L*δ) * mass dom.bounded := by
  refine Reversal.norm_bound dom.bounded ?_
  filter_upwards [Lp.coeFn_sub (l.act dom.isOpen z) (v.act dom.isOpen z),
    (l.act_ae dom.isOpen z).trans (l.congr dom.isOpen hz),
    (v.act_ae dom.isOpen z).trans (v.congr dom.isOpen hz)] with x he hl hv
  change |(l.act dom.isOpen z - v.act dom.isOpen z) x| ≤ _
  rw [he,Pi.sub_apply,hl,hv,Cut.Passage.apply,Cut.Passage.apply,← h]
  by_cases hx : x ∈ l.active
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact (hs.2 _).2.2 _ |>.trans (mul_le_mul_of_nonneg_left (hh x hx) hs.1)
  rw [indicator_of_notMem hx,indicator_of_notMem hx,sub_self,abs_zero]
  exact mul_nonneg hs.1 hδ.le

theorem passage_estimate (dom : Domain Ω Γ) {Q : Set (Scalar Ω)}
    (hQ : IsCompact Q) (he : 0 < ε) :
    ∃ δ > 0, ∀ l v : Cut.Passage Ω, l.active = v.active →
      (∀ x ∈ l.active, dist (l.back x) (v.back x) ≤ δ) →
      ∀ z ∈ Q, ‖l.operator dom.isOpen z - v.operator dom.isOpen z‖ < ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨H,_,_,M,_,L,h⟩ := sample_net dom hQ he'
  have hm := mass_nonneg dom.bounded
  let δ := ε/3/(1+|L| * mass dom.bounded)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro l v ha hb z hz
  obtain ⟨y,f,hy,hs,hz'⟩ := h z hz
  have h₁ := sample_estimate dom hd ha hb hy hs
  have h₂ := l.norm_act dom.isOpen (z-y)
  have h₃ := v.norm_act dom.isOpen (z-y)
  change ‖l.operator dom.isOpen (z-y)‖ ≤ _ at h₂
  change ‖v.operator dom.isOpen (z-y)‖ ≤ _ at h₃
  rw [map_sub] at h₂ h₃
  rw [norm_sub_rev] at h₃
  have hd' : δ*(1+|L| * mass dom.bounded) = ε/3 :=
    div_mul_cancel₀ _ (by positivity)
  rw [abs_of_nonneg hs.1] at hd'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (l.operator dom.isOpen y) _).trans_lt
  linarith only [h₁,h₂,h₃,hz',hd,hd',
    norm_sub_le_norm_sub_add_norm_sub (l.operator dom.isOpen y) (v.operator dom.isOpen y)
      (v.operator dom.isOpen z)]

variable {l v r : A → Cut.Passage Ω}

theorem Link.refl (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    (l : A → Cut.Passage Ω) : Link dom c Y φ l l := by
  intro T a d η ε _ hd _ hη he K _ _ _ u X f
  refine ⟨0,⟨le_rfl,hd⟩,0,.idle A _ _,fun i => ?_,X,fun k =>
    ⟨fun U _ hx => by rwa [add_zero],by simpa using he⟩⟩
  rw [add_zero]
  exact .idle hη _

theorem Link.comp (h : Link dom c Y φ l r) (h' : Link dom c Y φ r v) :
    Link dom c Y φ l v := by
  intro T a d η ε ha hd ht hη he K _ _ _ u X f
  obtain ⟨r,hr,α,bα,hα,Z,hZ⟩ := h' T a (d/2) η (ε/2) ha (half_pos hd)
    (by linarith only [ht,hd]) hη (half_pos he) K u X f
  have har := add_pos_of_pos_of_nonneg ha hr.1
  obtain ⟨s,hs,β,bβ,hβ,V,hV⟩ := h T (a+r) (d/2) η (ε/2) har (half_pos hd)
    (by linarith only [ht,hr.2]) hη (half_pos he) K u Z f
  have hab := le_add_of_nonneg_right (a := a) hr.1
  have hbt := le_add_of_nonneg_right (a := a+r) hs.1
  refine ⟨r+s,⟨add_nonneg hr.1 hs.1,by linarith only [hr.2,hs.2]⟩,α+β,?_,?_,V,?_⟩
  · rw [← add_assoc]
    exact bα.join bβ hab hbt
  · rw [← add_assoc]
    exact fun i => (hα i).append (hβ i)
  intro k
  rw [← add_assoc]
  exact ⟨(hZ k).1.append ((hα (u k)).admissible ha.le) ((hβ (u k)).admissible har.le)
    hab hbt (hV k).1,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (hV k).2 (hZ k).2).trans_eq (add_halves ε))⟩

theorem Link.limit
    (h : ∀ δ > 0, ∃ r, Link dom c Y φ l r ∧ ∀ i, (r i).active = (v i).active ∧
      ∀ x ∈ (r i).active, dist ((r i).back x) ((v i).back x) ≤ δ) :
    Link dom c Y φ l v := by
  intro T a d η ε ha hd ht hη he K _ _ _ u X f
  obtain ⟨δ,hδ,hb⟩ := passage_estimate dom (isCompact_range X.continuous) (half_pos he)
  obtain ⟨q,hq,hq'⟩ := h _ hδ
  obtain ⟨r,hr,α,bα,hα,Z,hZ⟩ := hq T a d η (ε/2) ha hd ht hη (half_pos he) K u X f
  refine ⟨r,hr,α,bα,hα,Z,fun k => ⟨(hZ k).1,?_⟩⟩
  have hk := hq' (u k)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (hZ k).2 (hb _ _ hk.1 hk.2 _ (mem_range_self k))).trans_eq (add_halves ε))

end SingleControl.ClearanceBridge.Vary
