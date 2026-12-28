module
public import SingleControl.Theorems.ConstantWall

/-! # Global bounded-domain obstructions under stationary interactions -/

@[expose] public noncomputable section
namespace SingleControl.Stationary
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution Shifts TwoDisk
open SingleControl.Counting
open scoped Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

/-- Once the quotient is finite-dimensional, only mixed interactions
with a steady first field are needed to count exceptional centres. -/
theorem Mix.count (h : Mix dom j E) (hc : IsClosed (E : Set V))
    [Module.Finite ℝ (Scalar Ω ⧸ vorticities (E.comap j.toLinearMap))] :
    let A := E.comap j.toLinearMap
    let S := exceptional Ω (LocalConvections A)
    S.Finite ∧ S.ncard ≤ 2 * Module.finrank ℝ (Scalar Ω ⧸ vorticities A) := by
  refine exceptional_bound dom.isOpen (bounded_interaction dom (h.interacts hc)) ?_
  intro p ρ hr hD ht
  obtain ⟨hψ,hn,hi,_⟩ := radial hr
  exact (Disk.lemma_5_1_bounded dom j hc (by linarith : 0 < ρ/2)
    (by linarith : ρ/2 < ρ) hD hψ hn hi hψ hn hi
    (fun y hy z hz => bounded_member.mp (ht y hy z hz))).2

/-- The full quotient and polynomial statement for any closed subspace
satisfying the stationary rule and local saturation. -/
theorem bounded (h : Mix dom j E) (hc : IsClosed (E : Set V)) (hl : Energy.Local j E) :
    let A := E.comap j.toLinearMap
    let r := Module.finrank ℝ (Scalar Ω ⧸ vorticities A)
    let S := exceptional Ω (LocalConvections A)
    Module.Finite ℝ (Scalar Ω ⧸ vorticities A) ∧ r ≤ 4 ∧
      S.Finite ∧ S.ncard ≤ 2*r ∧ Propagates A := by
  obtain ⟨hf,hr⟩ := h.rank hc hl
  obtain ⟨he,hn⟩ := h.count hc
  refine ⟨hf,hr,he,hn,?_⟩
  let _ := dom.simplyConnected
  have hΩ : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  intro ψ hψ
  exact polynomial_off_countable (Fold.punctured dom.isOpen hΩ he) he.countable
    (fun _ hx => bounded_near dom (hc.preimage j.continuous) hψ hx)

/-- On the wall the polynomial is constant, so only circulation and
possibly the disk's angular coordinate remain. -/
theorem Mix.moments (h : Mix dom j E) (hc : IsClosed (E : Set V)) (hl : Energy.Local j E) :
    MomentForm (E.comap j.toLinearMap) := by
  have hp := (bounded h hc hl).2.2.2.2
  obtain ⟨z,r,hr,hi,hloc⟩ := hl
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have he : IsClosed ((E.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  have hav := (tests_le_iff dom).mpr ((lemma_6_1 dom hr hsub he).mp hloc)
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  obtain ⟨d⟩ := Tests.traceData hsub hav (Tests.traceRich dom ho hn hsub hG)
    hG.flux (constant_paths dom _).paths he h.patch
  exact moment_form_of_traces dom hp d

end SingleControl.Stationary
