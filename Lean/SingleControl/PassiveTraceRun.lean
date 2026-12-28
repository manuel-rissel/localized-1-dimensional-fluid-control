module
public import SingleControl.PassiveTracePacket

/-! The reduced and physical fields translated to the prescribed slot. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
local notation "μ" => volume.restrict Ω
open Pulse.Cylinder (clock phase)
open SingleControl.ImpulseGeneral (unitSignal Source)
open SingleControl.Calibration (signedDrift)
open SingleControl.AppendixWall (wallPair wall trace_pair)
variable {A E : Set Plane} {δ C e : ℝ} {f : Frame e}

namespace Solution
variable (a : Solution Ω (s.r^2) M Y (offset s α) (offset s g))
  (dom : Domain Ω Γ) (hg : ContDiff ℝ ∞ (Function.uncurry g))

def flow (t : ℝ) := a.value (since s t)

def Q (t : ℝ) := a.state dom (offset_smooth s hg) (since s t)

def L (t : ℝ) := a.gradState dom (offset_smooth s hg) (since s t)

theorem cont_Q : ContinuousOn (a.Q dom hg) (Flux.times s.stop s.r) :=
  (a.state_cont dom (offset_smooth s hg)).comp
    (continuous_id.sub continuous_const).continuousOn (fun _ ht => since_in (s := s) ht)

theorem cont_L : ContinuousOn (a.L dom hg) (Flux.times s.stop s.r) :=
  (a.gradState_cont dom (offset_smooth s hg)).comp
    (continuous_id.sub continuous_const).continuousOn (fun _ ht => since_in (s := s) ht)

theorem Q_ae (ht : t ∈ Flux.times s.stop s.r) :
    ⇑(a.Q dom hg t) =ᵐ[μ] a.flow t := a.state_ae dom (offset_smooth s hg) (since_in ht)

theorem L_ae (ht : t ∈ s.window) :
    ⇑(a.L dom hg t) =ᵐ[μ] Spatial.gradient (a.flow t) :=
  a.gradState_ae dom (offset_smooth s hg) (since_open ht)

theorem wall_value (ht : t ∈ Flux.times s.stop s.r) {x : Plane} (hx : x ∈ frontier Ω) :
    a.flow t x = g t x :=
  (a.wall (since_in ht) hx).trans (congrFun (at_time s g t) x)

theorem trace (ht : t ∈ Flux.times s.stop s.r) :
    Planar.WallData.HasTrace dom (g t) (a.Q dom hg t) (a.L dom hg t) := by
  refine ⟨_,smooth_slice (offset_smooth s hg) (since s t),?_,a.graph dom
    (offset_smooth s hg) (since_in ht)⟩
  exact fun x _ => congrFun (at_time s g t) x

end Solution
end SingleControl.PassiveTrace
