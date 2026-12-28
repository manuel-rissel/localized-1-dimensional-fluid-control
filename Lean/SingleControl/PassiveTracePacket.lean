module
public import SingleControl.PassiveTraceClock

/-! A physical packet for independent drift and vorticity signals. -/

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

structure Packet (dom : Domain (interior A) Γ) (Y : Plane → Plane)
    (V₀ : H (interior A)) (C : ℝ) (s : Slot) (α : ℝ → ℝ) (g : Flow) where
  Q : ℝ → Scalar (interior A)
  L : ℝ → H (interior A)
  flow : Flow
  path : Source A Y C s.r s.stop (unitSignal s α) flow
  cont_Q : ContinuousOn Q (Flux.times s.stop s.r)
  cont_L : ContinuousOn L (Flux.times s.stop s.r)
  represents : ∀ t ∈ Flux.times s.stop s.r, ⇑(Q t) =ᵐ[volume.restrict (interior A)] flow t
  gradient : ∀ t ∈ s.window, ⇑(L t) =ᵐ[volume.restrict (interior A)] Spatial.gradient (flow t)
  wall : ∀ t ∈ Flux.times s.stop s.r, EqOn (flow t) (g t) (frontier A)
  trace : ∀ t ∈ Flux.times s.stop s.r, Planar.WallData.HasTrace dom (g t) (Q t) (L t)
  passive : PassiveFlux s Q (signedDrift α V₀ Q - L)

namespace Packet
variable {dom : Domain (interior A) Γ} {V : H (interior A)}
    (q : Packet dom Y V C s α g)

theorem pairing (hg : ContDiff ℝ ∞ (Function.uncurry g)) (ht : t ∈ Flux.times s.stop s.r) :
    TracePair (q.Q t) (q.L t) (wallPair (AppendixWall.wall dom hg) t) :=
  trace_pair dom ((Planar.WallData.trace_iff dom (smooth_slice hg t) (fun _ _ => rfl) _ _).mp
    (q.trace t ht))

theorem square : MemLp q.L 2 (volume.restrict (Flux.times s.stop s.r)) :=
  q.cont_L.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)

end Packet
end SingleControl.PassiveTrace
