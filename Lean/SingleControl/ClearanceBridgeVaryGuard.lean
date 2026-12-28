module
public import SingleControl.ClearanceBridge

/-! # Common protection of a compact collection of varying transport tubes -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Metric SingleControl.Bracket SingleControl.Chart

variable {K K' Ω Γ A E U : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}


variable {H : Set Plane} {A₀ : Type} {S : A₀ → ℝ} {C : A₀ → Set Plane}

theorem guard_union (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hc : IsCompact (⋃ i, Icc (0:ℝ) (S i) ×ˢ C i)) (hh : IsClosed H) (hi : H ⊆ Ω)
    (hp : ∀ i, ∀ t ∈ Icc (0:ℝ) (S i), ∀ x ∈ C i, Z.Φ t x ∉ E) :
    ∃ r > 0, ∃ B : Set (ℝ × ℝ × Plane), IsCompact B ∧
      (∀ i, ∀ t ∈ Icc (0:ℝ) (S i), ∀ x ∈ thickening r (C i), ∀ b ∈ Icc (0:ℝ) r, (b,t,x) ∈ B) ∧
      ∀ p ∈ B, orbit Y Z p ∉ E ∧ (p.2.2 ∈ H → orbit Y Z p ∈ Ω) := by
  let J := ({0} : Set ℝ) ×ˢ (⋃ i, Icc (0:ℝ) (S i) ×ˢ C i)
  have hj : IsCompact J := isCompact_singleton.prod hc
  have hm : Continuous (orbit Y Z) := Y.joint.continuous.comp
    (continuous_fst.prodMk (Z.joint.continuous.comp continuous_snd))
  let D := orbit Y Z ⁻¹' Eᶜ ∩ ((fun p : ℝ × ℝ × Plane => p.2.2) ⁻¹' Hᶜ ∪ orbit Y Z ⁻¹' Ω)
  have ho : IsOpen D := (he.isOpen_compl.preimage hm).inter
    ((hh.isOpen_compl.preimage continuous_snd.snd).union (dom.isOpen.preimage hm))
  have hs : J ⊆ D := by
    rintro ⟨b,t,x⟩ ⟨hb,hx'⟩
    obtain ⟨i,ht,hx⟩ := mem_iUnion.mp hx'
    change b = 0 at hb
    subst b
    simp only [D,mem_inter_iff,mem_preimage,mem_union,mem_compl_iff,orbit,Y.identity]
    refine ⟨hp i _ ht _ hx,or_iff_not_imp_left.mpr ?_⟩
    intro hx'
    exact one_sided Z dom hz he.isOpen_compl (disjoint_compl_left.mono_right inter_subset_right)
      (hi (not_not.mp hx')) ht.1 (fun s h => hp i s ⟨h.1,h.2.trans ht.2⟩ _ hx)
  obtain ⟨s,hs',hb⟩ := hj.exists_cthickening_subset_open ho hs
  refine ⟨s/2,half_pos hs',cthickening s J,hj.cthickening,?_,?_⟩
  · intro i t ht x hx b hb'
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    apply thickening_subset_cthickening
    refine mem_thickening_iff.mpr ⟨(0,t,y),⟨rfl,mem_iUnion.mpr ⟨i,ht,hy⟩⟩,?_⟩
    rw [Prod.dist_eq]
    change max (dist b 0) (dist (t,x) (t,y)) < s
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hb'.1,max_lt_iff,max_lt_iff,dist_self]
    exact ⟨hb'.2.trans_lt (half_lt_self hs'),hs',hxy.trans (half_lt_self hs')⟩
  · intro p hp
    obtain ⟨he',h⟩ := hb hp
    exact ⟨he',fun hx => h.resolve_left (fun hn => hn hx)⟩
theorem guards (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hw : E ⊆ frontier Ω) (hne : E.Nonempty)
    (hc : IsCompact (⋃ i, Icc (0:ℝ) (S i) ×ˢ C i)) (hh : IsClosed H) (hi : H ⊆ Ω)
    (hp : ∀ i, ∀ t ∈ Icc (0:ℝ) (S i), ∀ x ∈ C i, Z.Φ t x ∉ E) :
    ∃ R : ℝ, ∃ U : Set Plane, IsOpen U ∧ E ⊆ U ∧
      ∃ r > 0, ∃ d > 0, Ω ⊆ closedBall (0:Plane) R ∧
        ∀ i, Guard Y Z Ω (frontier Ω ∩ U) (C i) H (S i) R r d := by
  obtain ⟨r,hr,B,hB,hb,hs⟩ := guard_union Y Z dom hz he hc hh hi hp
  have hm : Continuous (orbit Y Z) := Y.joint.continuous.comp
    (continuous_fst.prodMk (Z.joint.continuous.comp continuous_snd))
  obtain ⟨R,hR⟩ := (dom.bounded.union (hB.image hm).isBounded).subset_closedBall (0:Plane)
  obtain ⟨a,ha,ha'⟩ := (hB.image hm).exists_thickening_subset_open he.isOpen_compl
    (image_subset_iff.mpr fun _ h => (hs _ h).1)
  let F := B ∩ (fun p : ℝ × ℝ × Plane => p.2.2) ⁻¹' H
  have hF : IsCompact F := hB.inter_right (hh.preimage continuous_snd.snd)
  obtain ⟨b,hb',hb''⟩ := (hF.image hm).exists_thickening_subset_open dom.isOpen
    (image_subset_iff.mpr fun _ h => (hs _ h.1).2 h.2)
  have hU : E ⊆ thickening (a/2) E :=
    fun x hx => mem_thickening_iff.mpr ⟨x,hx,by simpa using half_pos ha⟩
  refine ⟨R,thickening (a/2) E,isOpen_thickening,hU,r,hr,min (a/4) b,by positivity,
    (fun x hx => hR (Or.inl hx)),?_⟩
  intro i
  refine ⟨(fun x hx => hR (Or.inl hx)),?_⟩
  intro t ht x hx s hs'
  have hm' := hb i _ ht _ hx _ hs'
  let p := (s,t,x)
  have hp' : orbit Y Z p ∈ orbit Y Z '' B := mem_image_of_mem _ hm'
  refine ⟨hR (Or.inr hp'),?_,?_⟩
  · apply (le_infDist (hne.mono (subset_inter hw hU))).mpr
    intro y hy
    obtain ⟨w,hw',hy'⟩ := mem_thickening_iff.mp hy.2
    have h : a ≤ dist w (orbit Y Z p) := le_of_not_gt fun h =>
      ha' (mem_thickening_iff.mpr ⟨_,hp',h⟩) hw'
    change _ ≤ dist (orbit Y Z p) y
    have h' := h.trans (dist_triangle _ y _)
    rw [dist_comm w y,dist_comm y (orbit Y Z p)] at h'
    linarith only [h',hy',min_le_left (a/4) b]
  · intro hH y hy
    apply (min_le_right (a/4) b).trans
    apply le_of_not_gt
    intro h
    have hF' : orbit Y Z p ∈ orbit Y Z '' F := mem_image_of_mem _ (show p ∈ F from ⟨hm',hH⟩)
    have hyΩ : y ∈ Ω := hb'' (mem_thickening_iff.mpr ⟨_,hF',h⟩)
    exact hy.2 (dom.isOpen.interior_eq.symm ▸ hyΩ)

end SingleControl.ClearanceBridge.Vary
