module
public import Boundary.Statement
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Planar derivatives and local averages

The radius is measured in the product norm. The averaging kernel
itself is radial in the Euclidean coordinates. Its weighted mixed
derivatives commute in the sense recorded in RadialWeight.symm.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

def planarLap (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (1,0) (1,0) + fderiv ℝ (fderiv ℝ f) x (0,1) (0,1)

def wallDist (Ω : Set Plane) (x : Plane) : ℝ := Metric.infDist x (frontier Ω)

def planeCoord (j : Fin 2) (y : Plane) : ℝ := if j = 0 then y.1 else y.2

structure RadialWeight (χ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ Metric.closedBall 0 1
  nonneg : ∀ y, 0 ≤ χ y
  mass : (∫ y, χ y) = 1
  symm : ∀ (i j : Fin 2) (y : Plane),
    fderiv ℝ (fun z => planeCoord i z * χ z) y (axis j) =
    fderiv ℝ (fun z => planeCoord j z * χ z) y (axis i)

def radialMean (χ u : Plane → ℝ) (x : Plane) (j : Fin 2) (r : ℝ) : ℝ :=
  ∫ y, χ y * fderiv ℝ u (x + r • y) (axis j)

end LocalizedBoundary
