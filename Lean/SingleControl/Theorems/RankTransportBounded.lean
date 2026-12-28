module

public import SingleControl.Theorems.RankTransportOrbits
public import SingleControl.Theorems.CountingWall

/-! # The bounded-domain stationary rule, rank, and exceptional sets -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage
open Counting (vorticities)
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {e : VorticityEvolution Ω D}
  {N : Submodule ℝ (Scalar Ω)}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V} {k : Energy.Forcing}

theorem rank_of_flows (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    (ho : IsOpen D) (hn : D.Nonempty) (hi : D ⊆ Ω) (hl : LocalCurls E D)
    (hf : FlowData E D) :
    Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧
      Module.finrank ℝ (Scalar Ω ⧸ vorticities E) ≤ 4 := by
  have he := bounded_classes dom hc ho hn hi hl hf
  obtain ⟨_,hfin,hr⟩ := LocalMoments.rank dom ho hn hi (vorticities E) hl
  have ht : Function.Surjective (LocalMoments.classes (vorticities E) D).subtype :=
    fun x => ⟨⟨x,by rw [he]; exact Submodule.mem_top⟩,rfl⟩
  exact ⟨Module.Finite.of_surjective _ ht,(LinearMap.finrank_le_finrank_of_surjective ht).trans hr⟩

/-- Stationary rule on either bounded-domain phase space. -/
theorem bounded_rank (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W) (hl : Energy.Local j W) :
    let E := W.comap j.toLinearMap
    Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧
      Module.finrank ℝ (Scalar Ω ⧸ vorticities E) ≤ 4 := by
  obtain ⟨z,r,hr,hi,h⟩ := hl
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have he : IsClosed ((W.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have hlocal := (lemma_6_1 dom hr hsub he).mp h
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  exact rank_of_flows dom he ho hn hsub hlocal (Tests.flowData
    ((tests_le_iff dom).mpr hlocal) (Tests.traceRich dom ho hn hsub hG)
    hG.flux (Tests.allValues dom ho hsub hn) (constant_paths dom _).paths (AngularExample.constant_stable hs.pull))

/-- Feed primal transport into the disjoint-disk count and removal. -/
theorem bounded (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W) (hl : Energy.Local j W) :
    let E := W.comap j.toLinearMap
    let r := Module.finrank ℝ (Scalar Ω ⧸ vorticities E)
    let S := Counting.exceptional Ω (LocalConvections E)
    Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧ r ≤ 4 ∧
      S.Finite ∧ S.ncard ≤ 2*r ∧ Propagates E := by
  obtain ⟨hf,hr⟩ := bounded_rank dom hc hs hl
  have h := Counting.bounded_count dom hc hs
  exact ⟨hf,hr,h.1,h.2,Counting.bounded_polynomial dom hc hs⟩

end SingleControl.Theorems.RankTransport
