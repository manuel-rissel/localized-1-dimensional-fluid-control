module
public import SingleControl.FoldPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common component adjoining the entire base arc -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

structure Room (Q : Placement F) where
  D : Set Plane
  openD : IsOpen D
  conn : IsPreconnected D
  maps : ∀ j, MapsTo (Q.S j).act D Ω
  patch : ∃ A, Patch Ω D A ∧ frontier Ω ∩ A ⊆ c.ξ '' Ioo F.a F.b
  attached : ∀ s ∈ Ioo F.a F.b, c.ξ s ∈ closure D
  outer : ∀ x ∈ frontier D, ∃ j, (Q.S j).act x ∈ frontier Ω

namespace Placement
variable (Q : Placement F)

theorem arc_front (dom : Domain Ω Γ) {s : ℝ} (hs : s ∈ Ioo 0 c.L) : c.ξ s ∈ frontier Ω := by
  obtain ⟨U,_,he⟩ := dom.arc
  have hx := c.wall (Or.inl (Ioo_subset_Icc_self hs))
  exact (he.subset hx).2

theorem reaches {x : Plane} {s : ℝ} (hs : s ∈ Ioo F.a F.b)
    (hh : c.ξ s ∈ closure (connectedComponentIn Q.common x)) :
    ∀ᶠ y in 𝓝 (c.ξ s), y ∈ Ω → y ∈ connectedComponentIn Q.common x := by
  obtain ⟨A,ha,ho,_,_,hc,_,_,he⟩ := Q.crossing hs
  obtain ⟨y,hy,hm⟩ := mem_closure_iff.mp hh A ho ha
  have hi : Ω ∩ A ⊆ Q.common := fun z hz => (he z hz.2).mp hz.1
  have hu : Ω ∩ A ⊆ connectedComponentIn Q.common x := by
    rw [connectedComponentIn_eq hm]
    exact hc.subset_connectedComponentIn ⟨Q.sub (connectedComponentIn_subset _ _ hm),hy⟩ hi
  exact (ho.eventually_mem ha).mono fun _ h h' => hu ⟨h',h⟩

theorem entire {x : Plane} {s : ℝ} (hs : s ∈ Ioo F.a F.b)
    (hh : c.ξ s ∈ closure (connectedComponentIn Q.common x)) :
    ∀ t ∈ Ioo F.a F.b, c.ξ t ∈ closure (connectedComponentIn Q.common x) := by
  let D := connectedComponentIn Q.common x
  let A := c.ξ '' Ioo F.a F.b
  let V := interior {y | y ∈ Ω → y ∈ D}
  have ha : IsPreconnected A := isPreconnected_Ioo.image _ c.smooth.continuous.continuousOn
  have hsub : A ⊆ V ∪ (closure D)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases h : c.ξ t ∈ closure D
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (Q.reaches ht h))
    · exact Or.inr h
  have hn : (A ∩ V).Nonempty :=
    ⟨_,mem_image_of_mem _ hs,mem_interior_iff_mem_nhds.mpr (Q.reaches hs hh)⟩
  intro t ht
  by_contra h
  obtain ⟨y,⟨r,hr,rfl⟩,hy,hy'⟩ := ha V (closure D)ᶜ isOpen_interior isClosed_closure.isOpen_compl
    hsub hn ⟨_,mem_image_of_mem _ ht,h⟩
  have hu : ∀ᶠ y in 𝓝 (c.ξ r), y ∈ Ω → y ∈ D := mem_interior_iff_mem_nhds.mp hy
  exact hy' (mem_closure_iff_frequently.mpr
    (((mem_closure_iff_frequently.mp (arc_front dom (base_inside F hr)).1).and_eventually hu).mono
      fun _ h => h.2 h.1))

theorem room : Nonempty (Room Q) := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr F.lt
  obtain ⟨A,ha,ho,hc,⟨x,hx⟩,hp,hout,hw,he⟩ := Q.crossing hs
  let D := connectedComponentIn Q.common x
  have hi : Ω ∩ A ⊆ Q.common := fun z hz => (he z hz.2).mp hz.1
  have hu : Ω ∩ A ⊆ D := hp.subset_connectedComponentIn hx hi
  have hsub : D ⊆ Q.common := connectedComponentIn_subset _ _
  have hm (j) : MapsTo (Q.S j).act D Ω := fun _ h => hsub h j
  refine ⟨⟨D,Q.opened.connectedComponentIn,isPreconnected_connectedComponentIn,hm,
    ⟨A,⟨ho,hc,⟨x,hu hx,hx.2⟩,hout,hu⟩,hw⟩,Q.entire hs ?_,?_⟩⟩
  · exact mem_closure_iff_frequently.mpr
      (((mem_closure_iff_frequently.mp (arc_front dom (base_inside F hs)).1).and_eventually
        (ho.eventually_mem ha)).mono fun _ h => hu h)
  · intro z hz
    by_contra! hn
    have hz' : z ∈ Q.common := by
      intro j
      by_contra h
      exact hn j ⟨(hm j).closure (Q.S j).cont hz.1,fun h' => h (interior_subset h')⟩
    have hzz := mem_connectedComponentIn hz'
    obtain ⟨t,ht,hx⟩ := mem_closure_iff.mp hz.1 _ Q.opened.connectedComponentIn hzz
    have he' := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq ht).symm
    apply hz.2
    unfold D
    rw [Q.opened.connectedComponentIn.interior_eq, he']
    exact hzz

end Placement
end SingleControl.Fold

