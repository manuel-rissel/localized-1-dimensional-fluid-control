module
public import SingleControl.PulseRestartSlots
public import SingleControl.PulseRestartInputs

/-! # The two parts of the vorticity at a physical jump -/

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

def transfer (d : Inputs dom s v T δ h B p F β g σ φ) (i : ι) :=
  ⇑(d.motion i).operator

def left (r : ι → Scalar (interior A))
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i)) (i : ι) :=
  r i - (q i).Q (p i).stop

def added (d : Inputs dom s v T δ h B p F β g σ φ)
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i)) (i : ι) :=
  (d.motion i).operator ((q i).Q (p i).stop)

def moved (d : Inputs dom s v T δ h B p F β g σ φ) (r : ι → Scalar (interior A))
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i)) (i : ι) :=
  (d.motion i).operator (left r q i)

theorem split_transport (d : Inputs dom s v T δ h B p F β g σ φ)
    (r : ι → Scalar (interior A))
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i)) (i : ι) :
    d.transfer i (r i) = d.moved r q i + d.added q i :=
  (d.motion i).restart (r i) ((q i).Q (p i).stop)

theorem post_jump (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i))
    (hw : ∀ i, w (ends p i) = d.transfer i (r i)) (i : ι) :
    value dom w (ends p i) = recover dom (d.moved r q i + d.added q i) := by
  rw [value, hw, d.split_transport r q i]

theorem jump_law (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i))
    (hu : JumpLaw T (jet dom w) (rate l D M (jet dom w)) (value dom w) (ends p)
      (kick dom d.transfer r)) :
    JumpLaw T (jet dom w) (rate l D M (jet dom w)) (value dom w) (ends p) (fun i =>
      recover dom (d.moved r q i + d.added q i) -
        recover dom (left r q i + (q i).Q (p i).stop)) := by
  convert hu using 1
  ext1 i
  rw [kick, d.split_transport r q i, left, sub_add_cancel]

def passage (d : Inputs dom s v T δ h B p F β g σ φ) (r : ι → Scalar (interior A))
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i)) (i : ι) :
    Passage A B h (p i).r (left r q i) (d.moved r q i) (d.added q i)
      ((q i).flow (p i).stop) :=
  (d.motion i).passage _ ((q i).represents _
    (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _))))

theorem split_signal (d : Inputs dom s v T δ h B p F β g σ φ) :
    ∀ᵐ t ∂time T, (β + ∑ i, σ i) t • v.val 0 =
      β t • v.val 0 + pulseField p σ t • v.val 0 := by
  rw [signal_sum d.support]
  exact Eventually.of_forall fun _ => add_smul _ _ _

end Inputs
end SingleControl.PulseRestart
