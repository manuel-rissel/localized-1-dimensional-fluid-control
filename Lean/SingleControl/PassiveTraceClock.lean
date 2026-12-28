module
public import SingleControl.PassiveTraceRate
public import SingleControl.ImpulseGeneralRaw
public import SingleControl.PulseShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Arbitrary slot timing, with the drift independent of its scalar wall pulse. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
open Pulse.Cylinder (clock phase)
open SingleControl.ImpulseGeneral (unitSignal Source)
open SingleControl.Calibration (signedDrift)
open SingleControl.AppendixWall (wallPair wall trace_pair)
variable {A E : Set Plane} {δ C e : ℝ} {f : Frame e}

def start (s : Slot) := s.stop - s.r^2

def offset (s : Slot) {X : Type} (f : ℝ → X) (t : ℝ) := f (t + start s)

theorem offset_smooth (s : Slot) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry (offset s g)) :=
  hg.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

theorem shifted (s : Slot) (ha : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (offset s α) :=
  ha.comp (contDiff_id.add contDiff_const)

theorem offset_off (hs : tsupport g ⊆ s.window) : offset s g =ᶠ[𝓝 0] 0 := by
  have hh : start s ∉ tsupport g := fun h => (lt_irrefl _) (hs h).1
  have ht : Tendsto (fun t => t + start s) (𝓝 0) (𝓝 (start s)) := by
    simpa using! (continuous_id.add (continuous_const (y := start s))).tendsto 0
  filter_upwards [ht.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds hh)] with t h
  exact image_eq_zero_of_notMem_tsupport (f := g) h

theorem at_time {X : Type} (s : Slot) (a : ℝ → X) (t : ℝ) :
    offset s a (since s t) = a t := by
  rw [offset,since,start,sub_add_cancel]

theorem signal_eq (s : Slot) (α : ℝ → ℝ) (t : ℝ) :
    unitSignal s α (phase s.stop s.r t) / s.r = α t := by
  have hr := s.pos
  have hh : clock s.stop s.r (phase s.stop s.r t) = t := by
    unfold clock phase
    field_simp
    ring
  rw [unitSignal,hh]
  field_simp

theorem drift_bound {s : Slot}
    (h : ∀ t ∈ Flux.times s.stop s.r, |α t| ≤ C/s.r) :
    ∀ t ∈ Icc (0:ℝ) 1, |unitSignal s α t| ≤ C := by
  intro t ht
  rw [unitSignal,abs_mul,abs_of_pos s.pos]
  exact (mul_le_mul_of_nonneg_left (h _ (Cylinder.time_mem _ _ ht)) s.pos.le).trans_eq
    (mul_div_cancel₀ _ s.pos.ne')

end SingleControl.PassiveTrace
