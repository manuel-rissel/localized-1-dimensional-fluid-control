module
public import SingleControl.PulseSegmentBridgeTrace
import Planar.Approximation.Restart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restricting an uninterrupted evolution to a final gap and slot -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (normalSignal physical_velocity read_sum)
open Planar.WallData (HasTrace read trace_iff)
open scoped ContDiff InnerProductSpace Topology

variable {Ω : Set Plane} {s : Slot} {gap a : ℝ} {z : ℝ → Scalar Ω} {D : ℝ → H Ω}

theorem slot_time (ha : a ≤ origin s gap) {t : ℝ} (ht : t ∈ Icc (origin s gap) s.stop) :
    t - a ∈ Icc 0 (s.stop-a) :=
  ⟨sub_nonneg.mpr (ha.trans ht.1),sub_le_sub ht.2 le_rfl⟩

theorem slot_ae {p : ℝ → Prop} (ha : a ≤ origin s gap) (h : ∀ᵐ t ∂time (s.stop-a), p t) :
    ∀ᵐ t ∂volume.restrict (Icc (origin s gap) s.stop), p (t-a) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hm := (measurePreserving_sub_right volume a).quasiMeasurePreserving
  filter_upwards [hm.ae ((ae_restrict_iff' measurableSet_Icc).mp h)] with t ht hi
  exact ht (slot_time ha hi)

private theorem slot_duration (s : Slot) (gap a : ℝ) :
    span s gap = s.stop-a-(origin s gap-a) := by
  unfold span origin
  ring

private theorem slot_clock {E : Type} (w : ℝ → E) (s : Slot) (gap a : ℝ) :
    (fun t => w (t-a)) ∘ shift s gap = fun t => w (origin s gap-a+t) := by
  funext t
  rw [Function.comp_apply,SlotEnergy.shift,show origin s gap+t-a = origin s gap-a+t by ring]

theorem slot_square (ha : a ≤ origin s gap) (hd : MemLp D 2 (time (s.stop-a))) :
    MemLp ((fun t => D (t-a)) ∘ shift s gap) 2 (time (span s gap)) := by
  rw [slot_clock,slot_duration s gap a]
  exact Planar.FreeControl.shift hd (sub_nonneg.mpr ha) le_rfl

theorem slot_equation (ha : a ≤ origin s gap) (hg : 0 ≤ gap)
    (hd : MemLp D 2 (time (s.stop-a))) (hw : WeakFlux (s.stop-a) z D) :
    WeakFlux (span s gap) ((fun t => z (t-a)) ∘ shift s gap)
      ((fun t => D (t-a)) ∘ shift s gap) := by
  rw [slot_clock,slot_clock,slot_duration s gap a]
  exact Planar.Approximation.Bounded.restart_flux hw hd
    ⟨sub_nonneg.mpr ha,by unfold origin; linarith [sq_nonneg s.r]⟩

end SingleControl.ImpulseGeneral
