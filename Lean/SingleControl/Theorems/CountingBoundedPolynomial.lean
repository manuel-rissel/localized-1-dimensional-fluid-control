module

public import SingleControl.Theorems.CountingBounded
public import SingleControl.Theorems.CountingPolynomial
public import SingleControl.InteriorBridgeStress

/-! # The bounded-domain polynomial step after the exceptional point count -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Shifts TwoDisk WallEvolution
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {E : Submodule ℝ (X Ω)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {W : Submodule ℝ V} {k : Energy.Forcing}

/-- Each orthogonal vorticity is locally a member of Q on the complement
of the exceptional set, by the local stress criterion. -/
theorem bounded_near (dom : Domain Ω Γ) (hc : IsClosed (E : Set (X Ω)))
    {ψ : Scalar Ω} (hψ : CurlOrthogonal E ψ) {x : Plane}
    (hx : x ∈ Ω \ exceptional Ω (LocalConvections E)) :
    ∃ p, x ∈ agreement (⇑ψ) p := by
  have hl := not_not.mp (fun h => hx.2 ⟨hx.1,h⟩)
  obtain ⟨r,hr,_,hi,ht⟩ := hl
  have hD := subset_closure.trans hi
  have h := (lemma_6_1 dom hr hD hc).mp ht
  obtain ⟨p,hp⟩ := (InteriorBridge.polynomial_iff dom (disk_open _ _)
    (disk_nonempty _ hr) hD hc).mp h ψ hψ
  refine ⟨p,disk x r,(mem_disk hr).mpr (by simpa),disk_open _ _,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hD hp,
    ae_restrict_mem (disk_open x r).measurableSet] with y hy h using hy h

/-- Genuine continuation of local polynomials after deleting at most 2r points.
This argument does not call the global classification theorem. -/
theorem bounded_polynomial (dom : Domain Ω Γ) (hc : IsClosed (W : Set V))
    (hs : Energy.Stable dom j k W)
    [Module.Finite ℝ (Scalar Ω ⧸ vorticities (W.comap j.toLinearMap))] :
    Propagates (W.comap j.toLinearMap) := by
  let _ := dom.simplyConnected
  have hΩ : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hf := (bounded_count dom hc hs).1
  intro ψ hψ
  exact polynomial_off_countable (Fold.punctured dom.isOpen hΩ hf) hf.countable
    (fun _ hx => bounded_near dom (hc.preimage j.continuous) hψ hx)

end SingleControl.Counting
