module

public import SingleControl.Theorems.RankTransportIteration

/-! # The physical stationary flows in the short-time argument -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

open Planar.Interior.Transport (solution constantRule)

/-- Preservation for positive and negative time. -/
def PreservesPatch (N : Submodule ℝ (Scalar Ω)) (m : InteriorMotion Ω D) : Prop :=
  ∀ t f, m.ev.U t f ∈ N ↔ f ∈ N

theorem stationary_passive (hc : IsClosed (N : Set (Scalar Ω)))
    (ho : IsOpen D) (hi : D ⊆ Ω) (hp : patchTests Ω D ≤ N)
    {a : InteriorMotion Ω D} (ha : PreservesPatch N a)
    {B : Set Plane} (hb : IsOpen B) (hs : B ⊆ Ω) (hB : patchTests Ω B ≤ N) (t : ℝ) :
    patchTests Ω (a.φ t '' B) ≤ N := by
  intro z hz
  obtain ⟨f,rfl,h₀,ht,hv⟩ := a.tests t B hb hs z hz
  have hd (r : ℝ) : ∃ w ∈ N, HasDerivAt (fun s => a.ev.U s (f s)) w r := by
    refine ⟨_,(ha r _).mpr (supported_mem hc ho hi hp (a.ev.localCorrection _ (ht r))),?_⟩
    have h := moving_derivative a.ev.U a.ev.joint (linearized_derivative (ht r) a.ev r) (hv r)
    rwa [map_add,map_neg,add_right_comm,add_neg_cancel,zero_add] at h
  apply (ha t _).mp
  apply (Submodule.Quotient.mk_eq_zero N).mp
  exact (constant_class hc hd t).trans ((Submodule.Quotient.mk_eq_zero N).mpr
    (by rw [a.ev.zero]; exact hB h₀))

theorem stationary_directions (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (hR : Returns.Stable (constantRule dom) E) :
    ∀ x ∈ Ω, ∀ y : Plane, ∃ a : InteriorMotion Ω D,
      PreservesPatch (localSpace E D) a ∧ a.Tangent x y := by
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  have hav := (tests_le_iff dom).mpr hl
  intro x hx y
  obtain ⟨u,hu⟩ := Tests.allValues dom ho hi hn x hx y
  obtain ⟨v,hv,he⟩ := Tests.prescribed (Tests.traceRich dom ho hn hi hG) hG.flux u hx
  exact ⟨(solution v).m,stationary_invariant hc ho hn hi hl hR v (hav v.property) (hav hv),
    (he.trans hu) ▸ (solution v).tangent x hx⟩

/-- Both a stable patch and its relative complement are unions of open
orbits. There is no analyticity or dual-equation assumption here. -/
theorem stationary_open (h : ∀ x ∈ Ω, ∀ y : Plane, ∃ a : InteriorMotion Ω D,
      PreservesPatch N a ∧ a.Tangent x y)
    {P : Set Plane} (hs : P ⊆ Ω)
    (hi : ∀ a : InteriorMotion Ω D, PreservesPatch N a → ∀ t, MapsTo (a.φ t) P P) :
    IsOpen P := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨a,ha,hu⟩ := h x (hs hx) (1,0)
  obtain ⟨b,hb,hv⟩ := h x (hs hx) (0,1)
  have hspan (z : Plane) : ∃ s t : ℝ, s • ((1,0) : Plane) + t • ((0,1) : Plane) = z :=
    ⟨z.1,z.2,by ext <;> simp⟩
  apply mem_of_superset (a.two_neighborhood (hs hx) hu hv hspan)
  rintro _ ⟨st,rfl⟩
  exact hi b hb st.2 (hi a ha st.1 hx)

theorem stationary_exhaustion (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (hR : Returns.Stable (constantRule dom) E) : localSpace E D = ⊤ := by
  let N := localSpace E D
  have hd := stationary_directions hc ho hn hi hl hR
  have hN := localSpace_closed dom hc ho hn hi hl
  let P := {x | ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧ patchTests Ω B ≤ N}
  have hs : P ⊆ Ω := by
    rintro x ⟨B,hx,_,hB,_⟩
    exact hB hx
  have hinv (a : InteriorMotion Ω D) (ha : PreservesPatch N a) (t : ℝ) :
      MapsTo (a.φ t) P P := by
    rintro x ⟨B,hx,hb,hsub,hB⟩
    exact ⟨_,mem_image_of_mem _ hx,a.image_open dom.isOpen t hb hsub,a.image_subset t hsub,
      stationary_passive hN ho hi le_sup_right ha hb hsub hB t⟩
  have hP : IsOpen P := stationary_open hd hs hinv
  have hQ : IsOpen (Ω \ P) := by
    apply stationary_open hd sdiff_subset
    intro a ha t x hx
    refine ⟨a.maps t hx.1,fun hy => hx.2 ?_⟩
    have hz := hinv a ha (-t) hy
    rwa [a.inverse t hx.1] at hz
  let _ := dom.simplyConnected
  have hΩ : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨x,hx⟩ := hn
  have hh : Ω ⊆ P := by
    refine hΩ.subset_left_of_subset_union hP hQ disjoint_sdiff_self_right ?_
      ⟨x,hi hx,D,hx,ho,hi,le_sup_right⟩
    intro y hy
    by_cases h : y ∈ P
    · exact Or.inl h
    exact Or.inr ⟨hy,h⟩
  exact patch_exhaustion dom hN (fun _ hx => hh hx)

end SingleControl.Theorems.RankTransport
