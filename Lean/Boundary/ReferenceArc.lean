module
public import Boundary.Contact

/-!
# Geometric conditions for a prescribed velocity

The reference arcs and their wall contacts involve only the prescribed
field. The discrepancy between the actual drift and this field is
estimated separately in the norm of essentially bounded velocities.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter Spatial
open scoped Topology

variable {Ω : Set Plane}

def NearDrift (D : Drift Ω) (V : ℝ → Plane → Vec) (e : ℝ → ℝ) (C S : ℝ) : Prop :=
  MemLp e 2 (volume.restrict (Icc 0 S)) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), 0 ≤ e t ∧ ∃ U : H Ω,
      (∀ p : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω, D t p y = p y • U y) ∧
      ∀ᵐ y ∂volume.restrict Ω, ‖U y - V t y‖ ≤ C * e t

def ReferenceArc (Ω : Set Plane) (V : ℝ → Plane → Vec) (T : ℝ) (x : Plane)
    (a L : ℝ) (z : ℝ → Vec) : Prop :=
  0 ≤ a ∧ a ≤ T ∧ 0 ≤ L ∧ AbsolutelyContinuousOnInterval z 0 (T-a) ∧
    (∃ v : ℝ → Vec, MemLp v 2 (volume.restrict (Icc 0 (T-a))) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (T-a)), HasDerivAt z (v t) t ∧
        ∀ y ∈ Ω, ‖V (a+t) y - v t‖ ≤ L * ‖vector y-z t‖) ∧
    z (T-a) = vector x

def Sees (Ω : Set Plane) (V : ℝ → Plane → Vec) (T : ℝ) (u₀ : Scalar Ω)
    (f : ℝ → Plane → ℝ) (x : Plane) (k η L q : ℝ) : Prop :=
  ∃ (a : ℝ) (z : ℝ → Vec), ReferenceArc Ω V T x a L z ∧
    ((a = 0 ∧ ∀ᵐ y ∂volume.restrict Ω, ‖vector y-z 0‖ < q → |u₀ y-k| ≤ η) ∨
      (∀ y ∈ Ω, q ≤ ‖vector y-z 0‖)) ∧
    ∀ t ∈ Icc 0 (T-a), ∀ y ∈ frontier Ω, ‖vector y-z t‖ < q → |f (a+t) y-k| ≤ η

def ReversalGeometry (Ω : Set Plane) (S : ℝ) (V : ℝ → Plane → Vec)
    (f : ℝ → Plane → ℝ) : Prop :=
  ∃ L R H : ℝ, 0 ≤ L ∧ 0 < R ∧ 0 ≤ H ∧ ∀ q : ℝ, 0 < q → q < R →
    (∀ T ∈ Icc 0 S, ∀ x ∈ Ω, H*q < Metric.infDist x (frontier Ω) →
      Sees Ω V T 0 f x 0 0 L q) ∧
    (∀ x ∈ Ω, Sees Ω V S 0 f x 0 0 L q)

def LabelGeometry (S : ℝ) (V : ℝ → Plane → Vec) (q : TestSpace Ω)
    (f : ℕ → ℝ → Plane → ℝ) (k : ℕ → Scalar Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, ∀ η : ℝ, 0 < η → ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧
    ∀ n, Sees Ω V S q.val (f n) x (k n x) η L r

end LocalizedBoundary
