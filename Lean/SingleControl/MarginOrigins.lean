module
public import SingleControl.MarginFamily
import Mathlib.Tactic.Ring

/-! # The original effective pulses are the zero-margin family members -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {G J : RunLeg Ω}
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

variable {D : Chart Ω (frontier Ω)} {f : C(K,Drive Ω d)}

variable [pa : GatePair] {m : HarmonicLifts D} (j : TraceLifts m) {x z : Scalar Ω}
  {U : ℝ → H Ω}

theorem pull_origin (hd : 0 < d)
    (hi : ∃ s : ScalarSegment j 1 a (a+d) U
      (reconstruction m.mean.dom.curl_bijective x)
      (JointWall.delay a (padded Profiles.ρ (-σ) d (startMargin hd))) 0,
      s.graphBound ∧ z = s.z (a+d)) :
    pullRun j 1 σ a d U x z := by
  have he : Cut.signal σ (a+d) d =
      JointWall.delay a (padded Profiles.ρ (-σ) d (startMargin hd)) := by
    funext t
    simp only [Cut.signal,JointWall.delay,padded,span,startMargin,mul_zero,sub_zero,
      mul_one,add_sub_cancel_right]
    ring
  unfold pullRun Cut.Segment
  rw [he,mul_one,add_sub_cancel_right]
  exact hi

theorem push_origin (hd : 0 < d)
    (hi : ∃ s : ScalarSegment j 1 a (a+d) U
      (reconstruction m.mean.dom.curl_bijective x)
      0 (Wall.scale (JointWall.delay a (padded Cone.Transition.ψ σ d (startMargin hd)))),
      s.graphBound ∧ z = s.z (a+d)) :
    pushRun j 1 (2/3) σ a d U x z := by
  have he : signal (2/3) σ (a+d) d =
      Wall.scale (JointWall.delay a (padded Cone.Transition.ψ σ d (startMargin hd))) := by
    funext t
    simp only [signal,Wall.scale,JointWall.delay,padded,span,startMargin,mul_zero,sub_zero,
      mul_one,add_sub_cancel_right]
    ring
  unfold pushRun Forward
  rw [he,mul_one,add_sub_cancel_right]
  exact hi

end SingleControl.Reversal
