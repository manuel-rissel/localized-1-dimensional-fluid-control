module
public import Boundary.SwitchedGenerator
public import Boundary.SwitchedJacobian

/-!
# Geometry for the two-profile transport step

Two classical flows and the normal velocity on the first inlet suffice
for all changes of variables. The tests are smooth extensions of functions
in the coordinates of the averaged flow. In particular, neither the scalar
transport states nor their terminal affine dependence are inputs.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Spatial Characteristics Switched

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c} {S : ℝ}

structure SwitchedFields (flow : SteadyFlow c) (S : ℝ) where
  X : Plane → Plane
  Y : Plane → Plane
  A : ℝ
  first : Generator X A
  second : Generator Y A
  average : ∀ z ∈ Ω, flow.Z z = X z - (1/4:ℝ) • Y z
  flux : ∀ y ∈ Ioc (1:ℝ) 2, Transit.dot (c.n y 0,c.n y 1) (X (c.ξ y)) = -inlet c y
  tests : ∀ φ : TestSpace Ω, ∃ (L m : ℝ) (u : Test c X Y A L m S), Pullback flow φ u

namespace SwitchedFields

variable (d : SwitchedFields flow S)

def system : SwitchedMotion flow S where
  X := d.X
  Y := d.Y
  A := d.A
  motion := ⟨d.first.motion,d.second.motion⟩
  average := d.average
  jacobian := fun _ hd =>
    (Switched.Pair.mk d.first.motion d.second.motion).jacobian c hd
      ⟨d.first.joint,d.first.unit⟩ ⟨d.second.joint,d.second.unit⟩ d.flux
  tests := d.tests

def geometry (hd : Coordinates flow S) : SwitchedData flow S :=
  d.system.geometry hd

end SwitchedFields
end LocalizedBoundary
