module
public import SingleControl.PulseArcPhysical

/-! # Strong terminal convergence with the physical first and second moments -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
variable {u : Series c T b M d q h p}
open SingleControl.AppendixWall (Correction)
open SingleControl.ImpulseData.Coordinates
variable {a : Bounds u f s v B} {hc : c.path = f.point}
  {η : Type} [Fintype η] {K : ℝ} {l : VelocityInterpolation (interior A) K}
  {G₀ : Lp (H (interior A)) 2 (time T)} {Z : Correction c.L T}

theorem Physical.coordinates (r : Physical a tube hc η G₀ Z) :
    let Z₀ := samples dom r.continuous
    let S := space (v.val 0) Z₀
    ∃ z : Lp S 2 (time T), paths S T z = G₀ ∧
      Nonempty (Moments a tube hc η S.subtype (normal (v.val 0) Z₀) z Z) := by
  have hV := (Extension.field_smooth s.smooth).continuous.continuousOn
    (s := closure (interior A))
  have e := Coordinates.realize dom hV a.normal.field r.continuous
    (fun n => (u.plan n).cell) (fun n => (u.plan n).normal) r.fixed r.uniform r.expansion
    r.first r.strong
  refine e.elim fun w h₁ => h₁.elim fun C h₂ => h₂.elim fun y h₃ => h₃.elim fun z hz => ?_
  have hcoord := hz.2.2.2
  refine ⟨z,hcoord.2.2.2.2.2.1,⟨?_⟩⟩
  exact {
    fields := Coordinates.fields dom r.continuous
    weight := w
    cap := C
    nonneg := hz.1
    bound := hz.2.1
    shift := hz.2.2.1
    wall := r.wall
    trace := r.trace
    step := r.step
    packet := r.packet
    weak := r.weak
    regular := hcoord.1
    normal := hcoord.2.1
    e := generator (v.val 0) (samples dom r.continuous)
    values := hcoord.2.2.1
    velocity := y
    first := hcoord.2.2.2.1
    strong := hcoord.2.2.2.2.1 }

/-- Strong convergence of the cell drift is tested directly in spatial L².
Both the drift and the limiting force are ambient velocities. -/
theorem Physical.terminal (r : Physical a tube hc η G₀ Z)
    (l : VelocityInterpolation (interior A) K) :
    Terminal a tube hc l (LinearMap.id : H (interior A) →ₗ[ℝ] H (interior A)) G₀ Z :=
  r.coordinates.elim fun _ hz => hz.2.elim fun w => (w.terminal l).physical hz.1

end SingleControl.PulseRestart.Arc
