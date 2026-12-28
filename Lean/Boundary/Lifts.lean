module
public import Boundary.DiscDirichlet
public import Boundary.HarmonicPair

/-!
# The two harmonic velocities

All choices in this construction precede the data of the control problem.
The mean potential gives the steady flow. The first stream fixes the
second by the prescribed averaging relation. Both normal traces are
verified on the entire boundary.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial Characteristics Switched
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ}

structure NeumannData (c : Chart Ω Γ) (g : DiscMap Ω) where
  stream : Plane → ℝ
  potential : Plane → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) stream
  grad : ∀ x ∈ closure Ω, HasFDerivAt potential (Transit.dot (Extension.field stream x)) x
  extension : WallExtension g c
  formula : extension.Formula potential

theorem Domain.neumann (dom : Domain Ω Γ) (h : SmoothDirichlet Ω)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hc : c.Embedded) (g : DiscMap Ω) : Nonempty (NeumannData c g) := by
  have hd := DiscMap.regularBoundary dom (DiscMap.regularExtension dom (g.c1_of_dirichlet dom h))
  obtain ⟨a⟩ := DiscMap.wallExtension hd hc ht
  obtain ⟨u,_,he⟩ := a.representation dom hd h
  obtain ⟨H,_,hg,hf⟩ := a.potentials dom u.smooth he
  exact ⟨⟨u.ψ,H,u.smooth,hg,a,hf⟩⟩

def NeumannData.mean {g : DiscMap Ω} (d : NeumannData c g) (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)) : PotentialData c :=
  let a := d.extension.logChart dom.isOpen d.formula
  have hor : a.Oriented := d.extension.oriented dom.isOpen d.formula ht
  let h : HalfPlane.LogFormula c d.potential := ⟨a⟩
  h.potentialData dom d.smooth d.grad (a.flux_trace hor d.smooth d.grad)
    (a.outer (a.compatible hor) d.smooth d.grad)

def NeumannData.flow {g : DiscMap Ω} (d : NeumannData c g) (dom : Domain Ω Γ)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)) : SteadyFlow c :=
  (d.mean dom ht).steady

structure HarmonicLifts (c : Chart Ω Γ) where
  mean : PotentialData c
  first : Stream
  first_trace : first.Realizes c GatePair.P₁
  second_trace : (first.second mean.meanStream).Realizes c GatePair.P₂

theorem Domain.harmonic_lifts (dom : Domain Ω Γ) (h : SmoothDirichlet Ω)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hc : c.Embedded) : Nonempty (HarmonicLifts c) := by
  obtain ⟨g⟩ := dom.discMap
  obtain ⟨d⟩ := dom.neumann h ht hc g
  obtain ⟨s,h₁,h₂⟩ := (d.mean dom ht).harmonic_pair ht h
  exact ⟨⟨d.mean dom ht,s,h₁,h₂⟩⟩

namespace HarmonicLifts
variable (w : HarmonicLifts c)

def flow : SteadyFlow c := w.mean.steady

/-- Smooth test extensions with the required bounds on the inlet and its collar. -/
def Pullbacks (S : ℝ) : Prop :=
  ∀ φ : TestSpace Ω, ∃ (L m : ℝ)
    (u : Test c (w.first.extend w.mean.dom.bounded.closure).Z
      ((w.first.second w.mean.meanStream).extend w.mean.dom.bounded.closure).Z
      (w.first.speed w.mean.meanStream w.mean.dom.bounded.closure) L m S),
    Pullback w.flow φ u

def switched {S : ℝ} (h : w.Pullbacks S) : SwitchedStreams w.flow S :=
  w.mean.switched S w.first w.first_trace.inlet_flux h

end HarmonicLifts
end LocalizedBoundary
