module
public import SingleControl.PulseRestartParts

/-! # Constructing all the physical mesh data -/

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

namespace Inputs

/-- The two evolutions use the same physical body force. Their loads
differ by the Green pairing of the passive packets. -/
def assemble (d : Inputs dom s v T δ h B p F β g σ φ)
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i))
    (e : Data dom s v T F (β + ∑ i, σ i) (g + ∑ i, φ i) D M)
    (hG : BodyWall F (wallPair (wall dom d.bg.smooth)) G)
    (hN : Multiplies T (fun t => β t • v.val 0) N)
    (hP : Transported P N)
    (hu : JumpLaw T (jet dom w) (rate l D M (jet dom w)) (value dom w) (ends p)
      (kick dom d.transfer r))
    (hw : ∀ i, w (ends p i) = d.transfer i (r i))
    (hs : ∀ i, Nonempty (Segment dom (p i) (δ*h) (v.val 0) (σ i) (q i).Q
      (remainder p (fun j => (q j).Q) w) (q i).L (left r q i) d.bg.background)) :
    Raw dom (Extension.field s.ψ) (v.val 0) T δ h B p l G P where
  F := D
  body := F
  a := β
  bg := d.bg.background
  u := jet dom w
  U := value dom w
  W := w
  M := M
  N := N
  α := fun t => (β + ∑ i, σ i) t • v.val 0
  Q := fun i => (q i).Q
  L := fun i => (q i).L
  σ := σ
  flow := fun i => (q i).flow
  old := left r q
  moved := d.moved r q
  incoming := d.added q
  field := d.field
  forcing := hG
  packed := d.packed
  schedule := d.schedule
  radius := d.radius
  timingOnly := d.timing
  signal := fun i => (d.signal i).continuous
  support := d.support
  path := fun i => (q i).path
  represents := fun i => (q i).represents
  motion := d.passage r q
  outgoing := post_jump q hw
  law := jump_law q hu
  curl_ae := Eventually.of_forall fun _ => curl_reconstruction dom.curl_bijective _
  full := e.velocity
  background := hN
  transport := hP
  split := d.split_signal
  wind := d.wind
  bounded := d.bounded
  speed := d.speed
  trace := PassiveTrace.raw_trace d.packed d.inside q d.bg.smooth d.trace e.loading hG
  passive := fun i => (q i).passive
  gradient := fun i => (q i).square
  segment := fun i => Classical.choice (hs i)
  variation := d.variation

end Inputs
end SingleControl.PulseRestart
