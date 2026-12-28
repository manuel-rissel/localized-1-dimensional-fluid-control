module
public import SingleControl.CalibrationCut
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform slot bounds on physical trains -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 850000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

def Cut.Z (q : Cut dom T Δ γ h β C p l G B) := remainder p q.Q q.W

def Cut.R (q : Cut dom T Δ γ h β C p l G B) (i : ι) :=
  signedTotal dom (q.σ i) q.V (q.Q i) q.Z q.Y

def Cut.Control (q : Cut dom T Δ γ h β C p l G B) (D : ℝ) : Prop :=
  ∀ i, Flux.Bounds dom (q.Q i) q.Z q.Y (p i).r (p i).stop (q.S i) D

theorem Cut.graph (q : Cut dom T Δ γ h β C p l G B) :
    ∃ v : Cone.Rough.V (interior A) T, (∀ᵐ t ∂time T, curl (interior A) (v t) = q.Z t) ∧
      (∀ᵐ t ∂time T, val (interior A) (v t) = without dom p q.Q q.U t) ∧
      ∃ D : ℝ, ∀ᵐ t ∂time T, ‖recover dom (q.Z t)‖ ≤ D :=
  graph_exists dom q.law q.curl_ae (fun i => (q.path i).choose_spec.cont)

theorem Cut.measurable (q : Cut dom T Δ γ h β C p l G B) :
    AEStronglyMeasurable q.Z (time T) := by
  obtain ⟨v,he,_⟩ := q.graph
  exact ((curl (interior A)).comp_memLp' (Lp.memLp v)).aestronglyMeasurable.congr he

theorem all_controlled (dom : Domain (interior A) Γ) (hc : 0 ≤ C) :
    ∃ D ≥ C, ∀ {ι : Type*} [Fintype ι] {p : ι → Slot} {T Δ γ h β K : ℝ}
      {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
      (q : Cut dom T Δ γ h β C p l G B), q.Control D := by
  obtain ⟨D,_,hd⟩ := Flux.nonlinear dom C C hc hc
  refine ⟨max C D,le_max_left _ _,?_⟩
  intro ι _ p T Δ γ h β K l G B q i
  have hs := slot_in_time q.packed i
  have he := hd _ _ (p i).pos ((q.radius i).trans q.step) _ _ (q.path i).choose_spec q.Y
    (q.drift.mono_set hs) (q.speed.filter_mono (ae_mono (Measure.restrict_mono_set _ hs)))
    _ (q.nonneg i) q.Z (q.measurable.mono_set hs) (q.samples i)
  exact he.enlarge (p i).pos.le (q.nonneg i) (le_max_right _ _)

variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}

theorem Cut.square (c : q.Control D) : SquareField p q.R := by
  intro i
  refine signed_square (q.signal i) (c i) q.nn q.bounded
    (q.measurable.mono_set (slot_in_time q.packed i)) (q.samples i) (q.nonneg i) q.nn ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((q.path i).choose_spec.physical t ht).speed

theorem Cut.first (c : q.Control D) (hd : C ≤ D) (hs : D*h ≤ 1) (i : ι) :
    (∫ t in times (p i).stop (p i).r, ‖q.R i t‖) ≤ 2*D^2*h*(1+q.S i) := by
  have hh := q.schedule.step
  have hle := mul_le_mul_of_nonneg_right hd hh.le
  exact signed_first (q.signal i) (c i) (q.nn.trans hd) (q.bounded.mono fun _ h => h.trans hd)
    (q.measurable.mono_set (slot_in_time q.packed i)) (q.samples i) (q.nonneg i) hh
    ((q.radius i).trans hle) hs ((q.budget i).trans hle)

end SingleControl.Calibration
