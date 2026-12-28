module

public import SingleControl.Theorems.RankTransportLinearized
public import FlowAnalysis.TestLocalization
public import Planar.InteriorProof.TransportLp

/-! # Open orbits, finite localization, and exhaustion of the scalar quotient -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

/-- The available motions have two independent columns at each point.
All orbits are open, so the entire region is covered. -/
theorem bounded_cover (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (hf : FlowData E D) :
    ∀ x ∈ Ω, ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧
      patchTests Ω B ≤ localSpace E D := by
  let U := {x | ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧
    patchTests Ω B ≤ localSpace E D}
  have hs : U ⊆ Ω := by
    rintro x ⟨B,hx,_,hB,_⟩
    exact hB hx
  have hu : U.Nonempty := hn.imp fun x hx => ⟨D,hx,ho,hi,le_sup_right⟩
  have he : Ω ⊆ U := by
    apply hf.full_of_invariant dom hs hu
    rintro m hm t x ⟨B,hx,hopen,hB,hp⟩
    refine ⟨m.φ t '' B,mem_image_of_mem _ hx,m.image_open dom.isOpen t hopen hB,
      m.image_subset t hB,?_⟩
    intro z hz
    obtain ⟨f,rfl,h₀,ht,hv⟩ := m.tests t B hopen hB z hz
    exact bounded_passive dom hc ho hn hi hl hm.1 ht hv (hp h₀) t
  exact fun _ hx => he hx

open FlowAnalysis.KillingRigidity (localTests testOfSmoothCompact testOfSmoothCompact_apply)

/-- A finite partition is applied to the closed support of each test,
before passing to all L² vorticities by density. -/
theorem patch_exhaustion (dom : Domain Ω Γ) (hc : IsClosed (N : Set (Scalar Ω)))
    (h : ∀ x ∈ Ω, ∃ B : Set Plane, x ∈ B ∧ IsOpen B ∧ B ⊆ Ω ∧ patchTests Ω B ≤ N) :
    N = ⊤ := by
  choose B hx ho hi hp using fun x : Ω => h x x.property
  have hcov : Ω ⊆ ⋃ i, B i := fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  have hall : patchTests Ω Ω ≤ N := by
    rintro f ⟨g,hg,hs⟩
    obtain ⟨S,ψ,hψ,hpart⟩ := FlowAnalysis.TestLocalization.exists_finite_test_partition
      hg.1 hg.2.1 B ho (hs.trans hcov)
    let q : localTests Ω := testOfSmoothCompact hg.1 hg.2.1 hs
    let a (x : Ω) : localTests Ω := testOfSmoothCompact (hψ x).1 (hψ x).2.1
      ((hψ x).2.2.2.trans (hi x))
    have he : q = ∑ x ∈ S, a x := by
      apply Subtype.ext
      ext y
      rw [Submodule.coe_sum]
      simpa only [sum_apply,q,a,testOfSmoothCompact_apply] using congrFun hpart y
    have hq : Moments.testMap Ω Ω q = f := Lp.ext ((Moments.testLp_ae Ω q).trans hg.2.2.2)
    rw [← hq,he,map_sum]
    apply N.sum_mem
    intro x _
    exact hp x ⟨ψ x,⟨(hψ x).1,(hψ x).2.1,(hψ x).2.2.2.trans (hi x),
      (Moments.testLp_ae Ω (a x)).symm⟩,(hψ x).2.2.2⟩
  exact eq_top_iff.mpr fun f _ => closure_minimal hall hc (Transport.tests_dense dom f)

/-- The classes from the initial patch exhaust the global quotient. -/
theorem bounded_classes (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (hf : FlowData E D) : LocalMoments.classes (vorticities E) D = ⊤ := by
  have hall := patch_exhaustion dom (localSpace_closed dom hc ho hn hi hl)
    (bounded_cover dom hc ho hn hi hl hf)
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨f,rfl⟩ := (vorticities E).mkQ_surjective x
  have hh : f ∈ localSpace E D := by rw [hall]; exact Submodule.mem_top
  obtain ⟨u,hu,g,hg,rfl⟩ := Submodule.mem_sup.mp hh
  refine ⟨⟨g,hg⟩,?_⟩
  change (vorticities E).mkQ g = (vorticities E).mkQ (u+g)
  have hz : (vorticities E).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
  rw [map_add,hz,zero_add]

end SingleControl.Theorems.RankTransport
