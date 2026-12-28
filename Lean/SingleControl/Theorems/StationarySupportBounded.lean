module
public import SingleControl.Theorems.ConstantBounded
public import SingleControl.Theorems.RankTransportShort

/-! # Bounded-domain exhaustion and counting using only the stationary interaction rule -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.StationarySupport
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution Shifts TwoDisk
open SingleControl.Counting
open scoped Topology

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

/-- The original disk exhausts the L² quotient by compact support
propagation for the stationary fields, with no moving Euler paths. -/
theorem bounded_classes (h : Stationary.Mix dom j E) (hc : IsClosed (E : Set V))
    {z : Plane} {r : ℝ} (hr : 0 < r) (hi : disk z r ⊆ Ω)
    (hl : LocalConvections (E.comap j.toLinearMap) (disk z r)) :
    let M := vorticities (E.comap j.toLinearMap)
    LocalMoments.classes M (disk z r) = ⊤ ∧
      Module.Finite ℝ (Scalar Ω ⧸ M) ∧ Module.finrank ℝ (Scalar Ω ⧸ M) ≤ 4 := by
  have he : IsClosed ((E.comap j.toLinearMap : Submodule ℝ (X Ω)) : Set (X Ω)) :=
    hc.preimage j.continuous
  exact RankTransport.rank_by_support he (disk_open z r) (disk_nonempty z hr) hi
    ((lemma_6_1 dom hr hi he).mp hl) h.patch

/-- Propagate that same finite-dimensionality proof into the bound on
exceptional points and the polynomial classification off those points. -/
theorem bounded (h : Stationary.Mix dom j E) (hc : IsClosed (E : Set V)) (hl : Energy.Local j E) :
    let A := E.comap j.toLinearMap
    let r := Module.finrank ℝ (Scalar Ω ⧸ vorticities A)
    let S := exceptional Ω (LocalConvections A)
    Module.Finite ℝ (Scalar Ω ⧸ vorticities A) ∧ r ≤ 4 ∧
      S.Finite ∧ S.ncard ≤ 2*r ∧ Propagates A := by
  obtain ⟨z,r,hr,hi,hlocal⟩ := hl
  obtain ⟨_,hf,hrank⟩ := bounded_classes h hc hr (subset_closure.trans hi) hlocal
  obtain ⟨he,hn⟩ := h.count hc
  refine ⟨hf,hrank,he,hn,?_⟩
  let _ := dom.simplyConnected
  have hΩ : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  intro ψ hψ
  exact polynomial_off_countable (Fold.punctured dom.isOpen hΩ he) he.countable
    (fun _ hx => bounded_near dom (hc.preimage j.continuous) hψ hx)

end SingleControl.Theorems.StationarySupport
