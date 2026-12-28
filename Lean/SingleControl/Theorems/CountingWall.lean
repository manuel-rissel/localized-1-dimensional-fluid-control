module

public import SingleControl.Theorems.CountingBoundedPolynomial
public import SingleControl.Theorems.CountingRank

/-! # From a single bounded-domain disk to global polynomial and wall obstructions -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Shifts TwoDisk WallEvolution Passage

variable {Ω Γ : Set Plane} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V} {k : Energy.Forcing}

/-- The complete bounded-domain count and the resulting polynomial
representation, starting with a single locally saturating disk. -/
theorem bounded (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W) (hl : Energy.Local j W) :
    let E := W.comap j.toLinearMap
    let r := Module.finrank ℝ (Scalar Ω ⧸ vorticities E)
    let S := exceptional Ω (LocalConvections E)
    Module.Finite ℝ (Scalar Ω ⧸ vorticities E) ∧ r ≤ 4 ∧
      S.Finite ∧ S.ncard ≤ 2*r ∧ Propagates E := by
  obtain ⟨hf,hr⟩ := bounded_rank dom hc hs hl
  have h := bounded_count dom hc hs
  exact ⟨hf,hr,h.1,h.2,bounded_polynomial dom hc hs⟩

/-- Feed the polynomial obtained by counting into the wall argument
to recover the circulation and possible disk moment obstructions. -/
theorem bounded_moments (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W) (hl : Energy.Local j W) :
    MomentForm (W.comap j.toLinearMap) := by
  have hp := (bounded dom hc hs hl).2.2.2.2
  obtain ⟨z,r,hr,hi,h⟩ := hl
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have he : IsClosed ((W.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have hav := (tests_le_iff dom).mpr ((lemma_6_1 dom hr hsub he).mp h)
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  obtain ⟨d⟩ := Tests.traceData hsub hav (Tests.traceRich dom ho hn hsub hG)
    hG.flux (constant_paths dom _).paths he (AngularExample.constant_stable hs.pull)
  exact moment_form_of_traces dom hp d

end SingleControl.Counting
