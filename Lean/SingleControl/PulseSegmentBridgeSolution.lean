module
public import SingleControl.PulseSegmentBridgeClock
import Mathlib.Tactic.Linarith

/-! # The scalar segment of the actual wall solution before a jump -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (normalSignal physical_velocity read_sum)
open Planar.WallData (HasTrace read trace_iff)
open scoped ContDiff InnerProductSpace Topology

variable {A Γ : Set Plane} {dom : Domain (interior A) Γ} {s : Slot} {gap a T B : ℝ}
  {g φ γ : Flow} {stream : Switched.Stream} {V : H1 (interior A)} {α β σ : ℝ → ℝ}
  {x : Scalar (interior A)} {z Q Z : ℝ → Scalar (interior A)}
  {D L F P : ℝ → H (interior A)} {u : ℝ → H1 (interior A)}

private theorem advects_slot
    (hc : curlJet (interior A) V.val = 0)
    (hv : ⇑(V.val 0) =ᵐ[volume.restrict (interior A)]
      fun x => vector (Extension.field stream.ψ x))
    (ha : a ≤ origin s gap)
    (r : Planar.WallData.Solution dom 1 (s.stop-a) (fun t => F (a+t))
      (normalSignal dom stream (fun t => α (a+t))) (fun t => g (a+t)) x z D u)
    (hα : ∀ t ∈ Icc (origin s gap) s.stop, α t = β t + σ t)
    (hP : ∀ᵐ t ∂time (s.stop-a), ∀ᵐ y ∂volume.restrict (interior A),
      P t y = z t y • (u t).val 0 y) :
    ∀ᵐ v ∂time (span s gap), let t := shift s gap v
                             Flux.Advects dom (z (t-a)) (β t • V.val 0) (V.val 0)
                               (σ t) (P (t-a)) := by
  suffices hh : ∀ᵐ t ∂volume.restrict (Icc (origin s gap) s.stop),
      Flux.Advects dom (z (t-a)) (β t • V.val 0) (V.val 0) (σ t) (P (t-a)) from
    (shift_measure s gap).quasiMeasurePreserving.ae hh
  filter_upwards [slot_ae ha hP,ae_restrict_mem measurableSet_Icc] with t ht hi
  rw [physical_velocity dom stream hv hc r (slot_time ha hi),add_sub_cancel,hα t hi] at ht
  filter_upwards [ht,Lp.coeFn_add (recover dom (z (t-a))) ((β t + σ t) • V.val 0),
    Lp.coeFn_smul (β t + σ t) (V.val 0),Lp.coeFn_smul (β t) (V.val 0)]
    with y hy hu h₁ h₂
  rw [hy,hu,Pi.add_apply,h₁,Pi.smul_apply,add_smul,h₂,Pi.smul_apply,add_assoc]

/-- The sampling interval can start strictly later than the previous jump.
The end is always read from the left, with the passive contribution removed. -/
theorem segment_of_solution (bg : Background (interior A) T B β F)
    (hc : curlJet (interior A) V.val = 0)
    (hv : ⇑(V.val 0) =ᵐ[volume.restrict (interior A)]
      fun x => vector (Extension.field stream.ψ x))
    (ha : a ≤ origin s gap) (hg : 0 ≤ gap)
    (r : Planar.WallData.Solution dom 1 (s.stop-a) (fun t => F (a+t))
      (normalSignal dom stream (fun t => α (a+t))) (fun t => g (a+t)) x z D u)
    (hα : ∀ t ∈ Icc (origin s gap) s.stop, α t = β t + σ t)
    (hw : ∀ t ∈ Icc (origin s gap) s.stop,
      EqOn (γ t + SlotEnergy.extend s φ t) (g t) (frontier (interior A)))
    (hb : ∀ t ∈ Icc (origin s gap) s.stop, HasTrace dom (γ t) (bg.z t) (bg.D t))
    (hp : ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r), HasTrace dom (φ t) (Q t) (L t))
    (hz : ∀ t ∈ Ioo (origin s gap) s.stop, Z t = z (t-a) - SlotEnergy.extend s Q t) :
    Nonempty (Segment dom s gap (V.val 0) σ Q Z L (z (s.stop-a) - Q s.stop) bg) := by
  obtain ⟨P,hP,hd,he⟩ := r.transport
  simp only [one_smul] at hd he
  let W := fun t => z (t-a)
  let G := fun t => D (t-a)
  let R := fun t => P (t-a)
  have hi : (fun t => R t-G t+turnField (interior A) (F t)) =
      fun t => P (t-a)-D (t-a)+turnField (interior A) (F (a+(t-a))) := by
    funext t
    rw [add_sub_cancel]
  refine ⟨W,G,R,?_,slot_square ha r.dissipation,slot_graph hw hb hp ?_,
    advects_slot hc hv ha r hα hP,?_,?_,fun t ht => (hz t ht).symm,?_⟩
  · exact r.continuous.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ ht => slot_time ha ht)
  · simpa only [W,G,add_sub_cancel] using slot_ae ha r.trace
  · rw [hi]
    have hp₁ := slot_square ha hd
    exact hp₁
  · rw [hi]
    have hp₂ := slot_equation ha hg hd he
    exact hp₂
  · rw [pre,Pi.sub_apply,SlotEnergy.extend,indicator_of_mem
      (show s.stop ∈ Flux.times s.stop s.r from
        right_mem_Icc.mpr (sub_le_self _ (sq_nonneg s.r)))]

end SingleControl.ImpulseGeneral
