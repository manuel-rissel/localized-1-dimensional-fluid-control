module
public import SingleControl.CalibrationCutEquation
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Subtracted train on the original time interval -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1600000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}

def Cut.jet (q : Cut dom T Δ γ h β C p l G B) : Cone.Rough.V (interior A) T := q.graph.choose

theorem Cut.after (q : Cut dom T Δ γ h β C p l G B) (i : ι) :
    without dom p q.Q q.U (ends p i) = recover dom (q.moved i + q.incoming i) := by
  have hh (j : ι) : ends p i ∉ (p j).window := by
    intro ht
    have hn : i ≠ j := fun hij => (ne_of_lt ht.2) (congrArg (ends p) hij)
    exact (slot_order q.packed hn ht.2.le).not_gt ht.1
  rw [without,active_off hh,map_zero,sub_zero,q.outgoing]

def Cut.grid (c : q.Control D) (hd : C ≤ D) (hs : D*h ≤ 1) :
    Grid dom T Δ γ h β D p q.Z l (G+B q.jet) q.jet where
  U := without dom p q.Q q.U
  tangent := fun t ht => (Solenoidal (interior A)).sub_mem (q.law.tangent t ht)
    (val_mem (interior A) (reconstruction dom.curl_bijective (active p q.Q t)))
  agrees := q.graph.choose_spec.2.1
  S := q.S
  R := q.R
  old := q.old
  moved := q.moved
  incoming := q.incoming
  nn := q.nn.trans hd
  packed := q.packed
  schedule := q.schedule
  step := hs
  radius := fun i => (q.radius i).trans (mul_le_mul_of_nonneg_right hd q.schedule.step.le)
  mass := fun i => (q.mass i).trans (mul_le_mul_of_nonneg_right hd q.schedule.step.le)
  nonneg := q.nonneg
  sample := q.sample
  samples := q.samples
  square := Cut.square c
  first := Cut.first c hd hs
  displacement := fun i => (q.displacement i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd q.schedule.step.le) (q.nonneg i))
  packet := fun i => (q.packet i).mono hd
  outgoing := q.after
  contracted := q.contracted
  represents := Cut.rep q.graph.choose_spec.1
  bounded := q.graph.choose_spec.2.2
  equation := Cut.balance c q.graph.choose_spec.1 q.graph.choose_spec.2.2

end SingleControl.Calibration
