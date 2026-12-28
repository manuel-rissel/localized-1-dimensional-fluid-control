module
public import Boundary.SwitchedFields
public import Boundary.SteadyExtension

/-!
# Building the two switched flows from stream functions

Write ψ for the stream of the first pulse and σ for that of the averaged
field. The second pulse has stream 4(ψ − σ). The extension theorem supplies
two complete smooth flows and their speed bounds. Their agreement with the
original fields is needed only on the closed fluid domain.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial Characteristics Switched

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {flow : SteadyFlow c} {S : ℝ}

namespace Switched

/-- A classical stream function on a neighbourhood of the fluid, represented
by a smooth extension to the plane. -/
structure Stream where
  ψ : Plane → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ

namespace Stream

def second (first mean : Stream) : Stream where
  ψ := (4:ℝ) • (first.ψ - mean.ψ)
  smooth := (contDiff_const (c := (4:ℝ))).smul (first.smooth.sub mean.smooth)

omit spatialPair in
theorem average (first mean : Stream) (z : Plane) :
    Extension.field mean.ψ z = Extension.field first.ψ z -
      (1/4:ℝ) • Extension.field (first.second mean).ψ z := by
  have h₁ := first.smooth.differentiable (by simp) z
  have h₂ := mean.smooth.differentiable (by simp) z
  have hd := ((h₁.hasFDerivAt.sub h₂.hasFDerivAt).const_smul (4:ℝ)).fderiv
  simp only [second,Extension.field,hd,smul_apply,
    sub_apply,smul_eq_mul]
  ext <;> simp
  ring

def extend (s : Stream) (hb : Bornology.IsBounded (closure Ω)) :
    Extension.Flow (closure Ω) s.ψ :=
  Classical.choice (Extension.exists_extension hb s.ψ s.smooth)

def speed (first mean : Stream) (hb : Bornology.IsBounded (closure Ω)) :=
  max 1 (max (first.extend hb).bounded.choose ((first.second mean).extend hb).bounded.choose)

omit spatialPair in
theorem speed_ge (first mean : Stream) (hb : Bornology.IsBounded (closure Ω)) :
    1 ≤ first.speed mean hb := le_max_left _ _

end Stream

def generator {ψ : Plane → ℝ} (f : Extension.Flow (closure Ω) ψ)
    {A : ℝ} (hA : f.bounded.choose ≤ A) : Generator f.Z A where
  Φ := f.Φ
  identity := f.identity
  add := f.group
  joint := f.joint.differentiable (by simp)
  unit := fun t z => by
    change |LinearMap.det (fderiv ℝ (f.Φ t) z).toLinearMap| = 1
    rw [f.area,abs_one]
  curve := f.curve
  bounded := fun z => (f.bounded.choose_spec z).trans hA

end Switched

/-- The tests are regular extensions of the entrance-coordinate pullbacks
for the canonical extensions of the two stream fields. -/
structure SwitchedStreams (flow : SteadyFlow c) (S : ℝ) where
  bounded : Bornology.IsBounded (closure Ω)
  first : Switched.Stream
  mean : Switched.Stream
  agrees : ∀ z ∈ Ω, flow.Z z = Extension.field mean.ψ z
  flux : ∀ y ∈ Ioc (1:ℝ) 2, Transit.dot (c.n y 0,c.n y 1)
    (Extension.field first.ψ (c.ξ y)) = -inlet c y
  tests : ∀ φ : TestSpace Ω, ∃ (L m : ℝ)
    (u : Test c (first.extend bounded).Z ((first.second mean).extend bounded).Z
      (first.speed mean bounded) L m S), Pullback flow φ u

def SwitchedStreams.fields (d : SwitchedStreams flow S) : SwitchedFields flow S where
  X := (d.first.extend d.bounded).Z
  Y := ((d.first.second d.mean).extend d.bounded).Z
  A := d.first.speed d.mean d.bounded
  first := generator _ ((le_max_left _ _).trans (le_max_right _ _))
  second := generator _ ((le_max_right _ _).trans (le_max_right _ _))
  average := by
    intro z hz
    rw [d.agrees z hz,(d.first.extend d.bounded).agree z (subset_closure hz),
      ((d.first.second d.mean).extend d.bounded).agree z (subset_closure hz)]
    exact d.first.average d.mean z
  flux := by
    intro y hy
    have hy' : y ∈ Ioo (0:ℝ) 5 :=
      ⟨lt_trans (by norm_num) hy.1,hy.2.trans_lt (by norm_num)⟩
    have hz : c.ξ y ∈ closure Ω := (c.wall (c.image hy')).1
    rw [(d.first.extend d.bounded).agree _ hz]
    exact d.flux y hy
  tests := d.tests

/-- With the potential data already in hand, only the first stream and
the pullback extensions are required. -/
def PotentialData.switched (d : PotentialData c) (S : ℝ) (first : Switched.Stream)
    (hf : ∀ y ∈ Ioc (1:ℝ) 2, Transit.dot (c.n y 0,c.n y 1)
      (Extension.field first.ψ (c.ξ y)) = -inlet c y)
    (ht : ∀ φ : TestSpace Ω, ∃ (L m : ℝ)
      (u : Test c (first.extend d.dom.bounded.closure).Z
        ((first.second ⟨d.stream,d.smooth⟩).extend d.dom.bounded.closure).Z
        (first.speed ⟨d.stream,d.smooth⟩ d.dom.bounded.closure) L m S),
      Pullback d.steady φ u) : SwitchedStreams d.steady S where
  bounded := d.dom.bounded.closure
  first := first
  mean := ⟨d.stream,d.smooth⟩
  agrees := fun z hz =>
    (Classical.choice (Extension.exists_extension d.dom.bounded.closure d.stream d.smooth)).agree
      z (subset_closure hz)
  flux := hf
  tests := ht

end LocalizedBoundary
