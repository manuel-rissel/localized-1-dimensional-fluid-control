module

public import SingleControl.Theorems.RankTransportStationary

/-! # Rank and counting by the compact support argument -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

open Planar.Interior.Transport (constantRule)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V} {k : Energy.Forcing}

theorem rank_by_support (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (hR : Returns.Stable (constantRule dom) E) :
    LocalMoments.classes (vorticities E) D = ⊤ ∧
      Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧
      Module.finrank ℝ (Scalar Ω ⧸ vorticities E) ≤ 4 := by
  have hall := stationary_exhaustion hc ho hn hi hl hR
  have he : LocalMoments.classes (vorticities E) D = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨f,rfl⟩ := (vorticities E).mkQ_surjective x
    have hh : f ∈ localSpace E D := by rw [hall]; exact Submodule.mem_top
    obtain ⟨u,hu,g,hg,rfl⟩ := Submodule.mem_sup.mp hh
    refine ⟨⟨g,hg⟩,?_⟩
    change (vorticities E).mkQ g = (vorticities E).mkQ (u+g)
    have hz : (vorticities E).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
    rw [map_add,hz,zero_add]
  obtain ⟨_,hfin,hr⟩ := LocalMoments.rank dom ho hn hi (vorticities E) hl
  have ht : Function.Surjective (LocalMoments.classes (vorticities E) D).subtype :=
    fun x => ⟨⟨x,by rw [he]; exact Submodule.mem_top⟩,rfl⟩
  exact ⟨he,Module.Finite.of_surjective _ ht,(LinearMap.finrank_le_finrank_of_surjective ht).trans hr⟩

/-- End-to-end bounded result using simultaneous compact supports and
iteration for the finite family, followed by passive transport. -/
theorem bounded_by_support (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W) (hl : Energy.Local j W) :
    let E := W.comap j.toLinearMap
    let r := Module.finrank ℝ (Scalar Ω ⧸ vorticities E)
    let S := Counting.exceptional Ω (LocalConvections E)
    Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧ r ≤ 4 ∧
      S.Finite ∧ S.ncard ≤ 2*r ∧ Propagates E := by
  obtain ⟨z,r,hr,hi,h⟩ := hl
  have he : IsClosed ((W.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have hsub := subset_closure.trans hi
  have hlocal := (lemma_6_1 dom hr hsub he).mp h
  obtain ⟨_,hf,hd⟩ := rank_by_support he (disk_open z r) (disk_nonempty z hr) hsub hlocal
    (AngularExample.constant_stable hs.pull)
  have hn := Counting.bounded_count dom hc hs
  exact ⟨hf,hd,hn.1,hn.2,Counting.bounded_polynomial dom hc hs⟩

end SingleControl.Theorems.RankTransport
