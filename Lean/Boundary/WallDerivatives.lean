module
public import Boundary.Lifts
public import Boundary.WallDepth

/-!
# Derivatives of the inward depth at the inlet

The first derivative equals the incoming speed of the first profile.
The second is its product with the arclength label. The normalizations
of the ambient extensions have no effect on these two identities.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial Characteristics Switched

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

omit spatialPair in
theorem WallDepth.along_extend (d : WallDepth c) (s : Stream)
    (hb : Bornology.IsBounded (closure Ω)) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    along d.depth (s.extend hb).Z (c.ξ y) =
      -Transit.dot (c.n y 0,c.n y 1) (Extension.field s.ψ (c.ξ y)) := by
  rw [along, (s.extend hb).agree _ (c.wall (c.image hy)).1,
    ← PotentialData.deriv_pair, d.normal y hy]
  simp [Transit.dot,add_comm]

theorem HarmonicLifts.depth_flux (w : HarmonicLifts c) (d : WallDepth c) :
    ∀ y ∈ Ioc (1:ℝ) 2,
      along d.depth (w.first.extend w.mean.dom.bounded.closure).Z (c.ξ y) = inlet c y ∧
      along d.depth ((w.first.second w.mean.meanStream).extend
        w.mean.dom.bounded.closure).Z (c.ξ y) = GatePair.ratio y * inlet c y := by
  intro y hy
  have hy' : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [d.along_extend _ _ hy', d.along_extend _ _ hy', w.first_trace.inlet_flux y hy,
    w.second_trace.flux y hy',neg_neg]
  simp [GatePair.P₂_inlet y hy,inlet,c.rate_inlet y ⟨hy.1.le,hy.2⟩]
  ring

end LocalizedBoundary
