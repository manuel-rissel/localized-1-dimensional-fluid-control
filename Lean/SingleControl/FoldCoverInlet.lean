module
public import SingleControl.FoldRoom
public import SingleControl.FoldMaximum

/-! # Local connectedness of the fluid side of a copied arc -/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

/-- Near a point of an open inlet, small rectangles in the normal
coordinates have a connected part on the fluid side. -/
theorem inlet_connected (dom : Domain Ω Γ) {s : ℝ} (hs : s ∈ Ioo 0 c.L)
    {W : Set Plane} (hw : W ∈ 𝓝 (c.ξ s)) :
    ∃ A, IsOpen A ∧ c.ξ s ∈ A ∧ A ⊆ W ∧ IsPreconnected (Ω ∩ A) := by
  obtain ⟨J,hJ,_,ho⟩ := wallChart_local hs
  have hc : Continuous (wallChart c) := (inwardChart_smooth c).continuous
  have hm : wallChart c ⁻¹' W ∈ 𝓝 ((s,0) : Plane) :=
    hc.continuousAt.preimage_mem_nhds (by
      rw [show wallChart c (s,0) = c.ξ s from inwardChart_zero (inlet c) s]
      exact hw)
  obtain ⟨S,hS,T,hT,hsub⟩ := mem_nhds_prod_iff.mp
    (inter_mem hJ (inter_mem hm (wallChart_side dom hs)))
  obtain ⟨l,r,hsl,hS'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨k,m,hkm,hT'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  let B := Ioo l r ×ˢ Ioo k m
  let P := Ioo l r ×ˢ Ioo 0 m
  have hB : B ⊆ S ×ˢ T := fun _ h => ⟨hS' h.1,hT' h.2⟩
  have hP : P ⊆ B := fun _ h => ⟨h.1,hkm.1.trans h.2.1,h.2.2⟩
  have hi : B ⊆ J := fun _ h => (hsub (hB h)).1
  refine ⟨wallChart c '' B,ho B hi (isOpen_Ioo.prod isOpen_Ioo),
    ⟨(s,0),⟨hsl,hkm⟩,inwardChart_zero (inlet c) s⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hsub (hB hz)).2.1
  · have he : Ω ∩ (wallChart c '' B) = wallChart c '' P := by
      ext x
      constructor
      · rintro ⟨hx,z,hz,rfl⟩
        exact ⟨z,⟨hz.1,(hsub (hB hz)).2.2.mp hx,hz.2.2⟩,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨(hsub (hB (hP hz))).2.2.mpr hz.2.1,mem_image_of_mem _ (hP hz)⟩
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hc.continuousOn

/-- The nonzero signed probe at an arc point excludes any uncovered
fluid touching it. The region is closed, and every interior interface
is a common zero of all probes. -/
theorem inlet_filled (F : Family dom p ι) {K : Set Plane} (hk : IsClosed K)
    (hb : ∀ x ∈ frontier K, x ∈ Ω → ∀ q : Test F, q.U.ψ x = 0)
    (j : ι) {s : ℝ} (hs : s ∈ Ioo F.a F.b)
    (ht : c.ξ (F.e j*s+F.d j) ∈ closure (Ω ∩ K)) :
    c.ξ (F.e j*s+F.d j) ∉ closure (Ω \ K) := by
  obtain ⟨q,hq,_⟩ := centered F hs
  have hq0 : q.U.ψ (c.ξ (F.e j*s+F.d j)) ≠ 0 := by
    rw [q.value j s hs,hq,mul_one]
    rcases F.orient j with h|h <;> simp [h]
  have hw : q.U.ψ ⁻¹' ({0} : Set ℝ)ᶜ ∈ 𝓝 (c.ξ (F.e j*s+F.d j)) :=
    (isClosed_singleton.isOpen_compl.preimage q.U.smooth.continuous).mem_nhds hq0
  obtain ⟨A,ho,ha,hn,hc⟩ := inlet_connected dom (F.inside j s hs) hw
  have hu : Ω ∩ A ⊆ interior K ∪ Kᶜ := by
    rintro y ⟨hy,hA⟩
    by_cases hy' : y ∈ K
    · exact Or.inl (by_contra fun h => hn hA (hb y ⟨subset_closure hy',h⟩ hy q))
    exact Or.inr hy'
  obtain ⟨x,hx,hΩ,hK⟩ := mem_closure_iff.mp ht A ho ha
  have hi : x ∈ interior K := (hu ⟨hΩ,hx⟩).resolve_right fun h => h hK
  have hsub := hc.subset_left_of_subset_union isOpen_interior hk.isOpen_compl
    (disjoint_left.mpr (fun _ h h' => h' (interior_subset h))) hu ⟨x,⟨hΩ,hx⟩,hi⟩
  intro hm
  obtain ⟨y,hy,hΩ',hK'⟩ := mem_closure_iff.mp hm A ho ha
  exact hK' (interior_subset (hsub ⟨hΩ',hy⟩))

end SingleControl.Fold
