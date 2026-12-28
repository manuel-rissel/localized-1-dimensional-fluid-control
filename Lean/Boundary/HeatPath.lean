module
public import Boundary.ScalarTests
public import Boundary.CurlDifference

/-!
# Dirichlet heat flow with a divergence-form load

A prescribed flux F acts on the gradient of the test. The sign is
chosen so that the total flux is F minus κ times the gradient.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory

structure HeatPath {Ω : Set Plane} (κ T : ℝ) (x : Scalar Ω) (F : ℝ → H Ω) where
  z : ℝ → Scalar Ω
  G : ℝ → H Ω
  initial : z 0 = x
  continuous : ContinuousOn z (Icc 0 T)
  gradient : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), DirichletGraph (z t) (G t)
  dissipation : MemLp G 2 (volume.restrict (Icc 0 T))
  equation : WeakFlux T z (fun t => F t - κ • G t)

end LocalizedBoundary
