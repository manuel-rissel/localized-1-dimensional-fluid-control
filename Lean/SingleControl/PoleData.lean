module
public import SingleControl.TiedData

/-! # Green function data with one interior pole -/

@[expose] public noncomputable section
namespace SingleControl.Pole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl FlowAnalysis.PlanarHarmonic
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {z : Plane}

/-- The Dirichlet Green function with the sign for a positive singularity.
The cancellation is written with the inward wall derivative. -/
structure Green (Ω : Set Plane) (z : Plane) (G : Plane → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ G {z}ᶜ
  harmonic : ∀ x ∈ Ω, x ≠ z → coordinateLaplacian G x = 0
  wall : ∀ x ∈ frontier Ω, G x = 0
  pole : Tendsto G (𝓝[≠] z) atTop
  regularize : ∀ U ∈ 𝓝 z, ∃ H : Plane → ℝ, ContDiff ℝ ∞ H ∧ EqOn H G Uᶜ
  cancel : ∀ {Γ : Set Plane} (c : Arcs Ω Γ), Domain Ω Γ → ∀ U : Switched.Stream,
    U.Harmonic Ω → (∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → U.ψ x = 0) →
    U.ψ z = 0 → (∫ t in Ioo (0:ℝ) c.L, U.ψ (c.ξ t) * Separate.wallD c G t) = 0

end SingleControl.Pole
