module
public import SingleControl.PulseRestartAssemble

/-! # The physical finite-mesh existence theorem -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall (wallPair wall)
open SingleControl.Mesh (rate)
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse.Cartesian.SlotEnergy SingleControl.ImpulseGeneral
open SingleControl.PassiveTrace (Packet)
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {v : H1 (interior A)}
  {s : Switched.Stream} {ι : Type} [Fintype ι] {p : ι → Slot}
  {T K B h δ : ℝ} {l : VelocityInterpolation (interior A) K}
  {F : ℝ → H (interior A)} {β : ℝ → ℝ} {g : Flow} {σ : ι → ℝ → ℝ} {φ : ι → Flow}
  {D G : Load (interior A) T} {M : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {bg : Background (interior A) T B β F}

variable {x : Scalar (interior A)} {d : Inputs dom s v T δ h B p F β g σ φ}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
  {N : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i)}
  {w : ℝ → Scalar (interior A)} {r : ι → Scalar (interior A)}

/-- The selected solution uses precisely the given signals, partial maps,
passive flows, initial vorticity and wall data. The displayed fields are
kept separately so that one can impose the cell moments before solving. -/
structure Realizes (d : Inputs dom s v T δ h B p F β g σ φ)
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i))
    (x : Scalar (interior A))
    (a : Raw dom (Extension.field s.ψ) (v.val 0) T δ h B p l G P) : Prop where
  initial : a.U 0 = recover dom x
  start : a.W 0 = x
  field : a.U = value dom a.W
  body : a.body = F
  amplitude : a.a = β
  signal : a.σ = σ
  packet : a.flow = fun i => (q i).flow
  survivor : (fun i => (a.motion i).S) = fun i => (d.motion i).S
  partial_map : (fun i => (a.motion i).F) = fun i => (d.motion i).F
  incoming : a.incoming = d.added q
  wall : ∀ i, ∀ t ∈ Flux.times (p i).stop (p i).r,
    EqOn (a.flow i t) (φ i t) (frontier A)
  forcing : BodyWall F (wallPair (AppendixWall.wall dom (PassiveTrace.train_smooth d.bg.smooth d.trace))) a.F

/-- Existence from the prescribed coefficients for any given passive packets.
In particular the jump and scalar laws are derived from the nonlinear
solution operator, for every finite mesh. -/
theorem Inputs.realize (d : Inputs dom s v T δ h B p F β g σ φ)
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i))
    (l : VelocityInterpolation (interior A) K) (x : Scalar (interior A))
    (hG : BodyWall F (wallPair (wall dom d.bg.smooth)) G) :
    ∃ P, ∃ a : Raw dom (Extension.field s.ψ) (v.val 0) T δ h B p l G P, Realizes d q x a := by
  refine d.prepare.elim fun D hD => hD.elim fun M e => ?_
  refine d.background.elim fun N hN => hN.elim fun P hP => ?_
  refine (e.slots d.bg.background l d.time_pos d.last d.schedule d.support d.inside q
    (fun t _ => d.bg.trace t) d.transfer x).elim fun w hw => hw.elim fun r hr => ?_
  exact ⟨P,d.assemble q e hG hP.1 hP.2 hr.2.1 hr.2.2.1 hr.2.2.2,congrArg (recover dom) hr.1,
    hr.1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun i => (q i).wall,e.loading⟩

/-- Both the passive packets and the active solution exist. -/
theorem Inputs.solve {J ε : ℝ} {f : Frame J}
    (d : Inputs dom s v T δ h B p F β g σ φ)
    (tube : Tube f A E ε) (l : VelocityInterpolation (interior A) K) (x : Scalar (interior A)) :
    ∃ (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i))
      (G : Load (interior A) T) (P : V (interior A) T →L[ℝ] Load (interior A) T)
      (a : Raw dom (Extension.field s.ψ) (v.val 0) T δ h B p l G P),
      BodyWall F (wallPair (wall dom d.bg.smooth)) G ∧ Realizes d q x a := by
  exact (d.packets tube).elim fun q _ =>
    (PassiveTrace.body_wall dom d.bg.smooth d.bg.force).elim fun G hG =>
    (d.realize q l x hG).elim fun P hP => hP.elim fun a ha => ⟨q,G,P,a,hG,ha⟩

end SingleControl.PulseRestart
