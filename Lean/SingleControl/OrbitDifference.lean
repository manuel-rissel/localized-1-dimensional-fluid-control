module
public import SingleControl.OrbitDifferenceBounded
public import SingleControl.OrbitDifferenceTorus

/-! # The periodic return lemma with self-advection in the return space -/

@[expose] public noncomputable section
namespace SingleControl.OrbitDifference
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

/-- For j equal to the identity or to the velocity inclusion this is the
bounded-domain periodic return lemma in V or H respectively. -/
theorem periodic_bounded {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {j : X Ω →L[ℝ] Z} {kind : Energy.Forcing} {A : Submodule ℝ Z}
    (hy : Orbit dom Y D S) (hS : 0 < S) (hc : IsClosed (A : Set Z))
    (hr : Energy.Stable dom j kind A)
    (h₀ : j (state dom (Y.q 0)) ∈ A) (hd : j (state dom D) ∈ A)
    (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 S)
    (h : ∀ s ∈ Ioo a b, ∀ t, j (convection dom (Y.q (t-s)-Y.q t)) ∈ A)
    (t : ℝ) : j (state dom (Y.q t)) ∈ A :=
  bounded_periodic (E := A.comap j.toLinearMap) hy hS (hc.preimage j.continuous) hr.pull
    h₀ hd hab hi h t

end SingleControl.OrbitDifference
