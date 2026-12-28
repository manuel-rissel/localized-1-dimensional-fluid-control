module
public import SingleControl.FoldRoom
public import SingleControl.PoleData

/-! # A boundary overlap whose images avoid a closed neighborhood of the pole -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

private theorem reaches_wall {V : Set Plane} {Q : Placement F} (r : Room Q)
    (h : Patch Ω r.D V) : (frontier Ω ∩ V).Nonempty := by
  obtain ⟨x,hx,hV⟩ := h.cross
  have hi : x ∈ Ω := Q.sub (show x ∈ Q.common from fun i => r.maps i hx)
  obtain ⟨E,hE,⟨y,hy⟩,he⟩ := h.outside
  have ho : y ∉ closure Ω := by
    intro hz
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hz E hE hy
    exact (he hz).2 hz'
  by_contra hn
  have hu : V ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro z hz
    by_cases hm : z ∈ Ω
    · exact Or.inl hm
    exact Or.inr (fun h => hn ⟨z,⟨h,fun h' => hm (interior_subset h')⟩,hz⟩)
  obtain ⟨w,_,hw,hw'⟩ := h.conn _ _ dom.isOpen isClosed_closure.isOpen_compl hu
    ⟨x,hV,hi⟩ ⟨y,(he hy).1,ho⟩
  exact hw' (subset_closure hw)

/-- Shrink in the smooth collar coordinates. The open rectangle, its
positive half, and its negative half give the three required sets. -/
private theorem small_patch (dom : Domain Ω Γ) {s : ℝ} (hs : s ∈ Ioo 0 c.L)
    {V : Set Plane} (hV : V ∈ 𝓝 (c.ξ s)) :
    ∃ A ⊆ V, Patch Ω (Ω ∩ A) A ∧ IsPreconnected (Ω ∩ A) ∧ (Ω ∩ A).Nonempty := by
  let f := wallChart c
  have hf : Continuous f := (inwardChart_smooth c).continuous
  have hv : f ⁻¹' V ∈ 𝓝 ((s,0) : Plane) :=
    (hf.tendsto (s,0)) (by rwa [show f (s,0) = c.ξ s from inwardChart_zero (inlet c) s])
  obtain ⟨J,hJ,_,ho⟩ := wallChart_local hs
  obtain ⟨S,hS,T,hT,hsub⟩ := mem_nhds_prod_iff.mp
    (inter_mem (inter_mem hJ hv) (wallChart_side dom hs))
  obtain ⟨l,r,hsl,hS'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨k,m,hkm,hT'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  let R := Ioo l r ×ˢ Ioo k m
  let M := Ioo l r ×ˢ Ioo k 0
  let P := Ioo l r ×ˢ Ioo 0 m
  have hR : R ⊆ S ×ˢ T := fun _ h => ⟨hS' h.1,hT' h.2⟩
  have hM : M ⊆ R := fun _ h => ⟨h.1,h.2.1,h.2.2.trans hkm.2⟩
  have hP : P ⊆ R := fun _ h => ⟨h.1,hkm.1.trans h.2.1,h.2.2⟩
  have hJ' : R ⊆ J := fun _ h => (hsub (hR h)).1.1
  let A := f '' R
  let E := f '' M
  have hA : A ⊆ V := image_subset_iff.mpr (fun _ h => (hsub (hR h)).1.2)
  have hout : E ⊆ A \ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_image_of_mem f (hM hz),
      fun h => hz.2.2.not_ge (((hsub (hR (hM hz))).2.mp h).le)⟩
  have hin : Ω ∩ A = f '' P := by
    ext y
    constructor
    · rintro ⟨hy,z,hz,rfl⟩
      exact ⟨z,⟨hz.1,(hsub (hR hz)).2.mp hy,hz.2.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(hsub (hR (hP hz))).2.mpr hz.2.1,mem_image_of_mem f (hP hz)⟩
  have hn : (Ω ∩ A).Nonempty := by
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hkm.2
    rw [hin]
    exact ⟨f (s,t),(s,t),⟨hsl,ht⟩,rfl⟩
  refine ⟨A,hA,⟨ho R hJ' (isOpen_Ioo.prod isOpen_Ioo),
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image f hf.continuousOn,
    hn.mono (fun _ h => ⟨h,h.2⟩),⟨E,ho M (hM.trans hJ') (isOpen_Ioo.prod isOpen_Ioo),
      ?_,hout⟩,Subset.rfl⟩,?_,hn⟩
  · obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hkm.1
    exact ⟨f (s,t),(s,t),⟨hsl,ht⟩,rfl⟩
  rw [hin]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image f hf.continuousOn

theorem seed {Q : Placement F} (r : Room Q) {z : Plane} (hz : z ∈ Ω) :
    ∃ W U A : Set Plane, IsOpen W ∧ z ∈ W ∧ closure W ⊆ Ω ∧
      IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧ U ⊆ r.D ∧ Patch Ω U A ∧
      frontier Ω ∩ A ⊆ c.ξ '' Ioo F.a F.b ∧
      ∀ x ∈ U, ∀ j, (Q.S j).act x ∉ closure W := by
  obtain ⟨W,hw,hz',hW,_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    dom.isOpen (singleton_subset_iff.mpr hz)
  obtain ⟨V,hV,hbase⟩ := r.patch
  obtain ⟨x,hx⟩ := reaches_wall r hV
  obtain ⟨s,hs,rfl⟩ := hbase hx
  have ha : ∀ᶠ y in 𝓝 (c.ξ s), ∀ j, (Q.S j).act y ∉ closure W := by
    apply eventually_all.mpr
    intro j
    have hn : (Q.S j).act (c.ξ s) ∉ closure W := by
      rw [Q.point j s hs]
      have h := (Placement.arc_front dom (F.inside j s hs)).2
      rw [dom.isOpen.interior_eq] at h
      exact fun h' => h (hW h')
    exact ((Q.S j).cont.tendsto _).eventually (isClosed_closure.isOpen_compl.eventually_mem hn)
  obtain ⟨A,hA,hp,hc,he⟩ := small_patch dom (base_inside F hs)
    (inter_mem (hV.op.mem_nhds hx.2) ha)
  exact ⟨W,Ω ∩ A,A,hw,hz' (mem_singleton z),hW,dom.isOpen.inter hp.op,hc,he,
    fun _ h => hV.inside ⟨h.1,(hA h.2).1⟩,hp,
    fun _ h => hbase ⟨h.1,(hA h.2).1⟩,fun _ h => (hA h.2).2⟩

end SingleControl.Fold
