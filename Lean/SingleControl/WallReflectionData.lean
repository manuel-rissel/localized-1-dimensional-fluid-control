module
public import SingleControl.Wall
public import Boundary.Change

/-!
# A line reflection and its action in arclength coordinates

A Euclidean orthogonal map that anticommutes with the positive quarter
turn reverses orientation. The affine map fixes its chosen centre.
Arclength parity is given on the disjoint union of the two open arcs.
-/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open Planar.ArcControl
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ}


structure Mirror where
  o : Vec
  L : Vec ≃ₗᵢ[ℝ] Vec
  invol : Function.Involutive L
  anti : ∀ v, L (turn v) = -turn (L v)

def Mirror.act (S : Mirror) (x : Plane) : Plane :=
  vectorEquiv.symm (S.L (vectorEquiv x - S.o) + S.o)

structure Symmetric (S : Mirror) (p : Densities c) (φ : ℝ → ℝ) : Prop where
  maps : MapsTo S.act Ω Ω
  arcs : ∃ τ : ℝ → ℝ,
    MeasurePreserving τ (volume.restrict (Planar.ArcControl.region c))
      (volume.restrict (Planar.ArcControl.region c)) ∧
    ∀ y ∈ Planar.ArcControl.region c, τ y ∈ Planar.ArcControl.region c ∧
      c.ξ (τ y) = S.act (c.ξ y) ∧ c.n (τ y) = S.L (c.n y) ∧
      p.v (τ y) - p.u (τ y) = p.v y - p.u y ∧ φ (τ y) = -φ y

end SingleControl.Reflection
