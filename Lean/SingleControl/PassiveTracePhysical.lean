module
public import SingleControl.PassiveTracePhysicalSignal
public import SingleControl.ImpulseDataLoad

/-! # The physical wall trace and the volume representation of its load -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {L δ θ T : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ}
  {φ ψ : Plane → ℝ} {u g : Flow}


open SingleControl.AppendixWall (Correction correction correction_ae wallPair wall smooth_slice)

theorem physical_correction (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (signal : Correction L T) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hs : ∀ᵐ t ∂time T, ⇑(signal t) =ᵐ[volume.restrict (Ico (0:ℝ) L)] g t ∘ f.point) :
    ∀ᵐ t ∂time T, ∀ w, correction tube dom T signal t w = wallPair (wall dom hg) t w := by
  filter_upwards [correction_ae tube dom signal,hs] with t hc he
  intro w
  exact (hc w).trans (full_pair tube dom (smooth_slice hg t) he w)

/-- Exact representation of the background load when the signal agrees
with the prescribed ambient wall field in time and arclength. -/
theorem physical_load (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (body : Lp (H (interior A)) 2 (time T)) (signal : Correction L T)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hs : ∀ᵐ t ∂time T, ⇑(signal t) =ᵐ[volume.restrict (Ico (0:ℝ) L)] g t ∘ f.point) :
    BodyWall (⇑body) (wallPair (wall dom hg)) (ImpulseData.load tube dom body signal) := by
  unfold ImpulseData.load
  filter_upwards [body_eq body,physical_correction tube dom signal hg hs,
    Lp.coeFn_add (Cone.Rough.body (interior A) T body) (correction tube dom T signal)]
    with t hb hc ha
  intro w
  let e := fun Z : X (interior A) →L[ℝ] ℝ => Z w
  exact (congrArg e ha).trans (congrArg₂ (· + ·) (congrArg e hb) (hc w))

end SingleControl.PassiveTrace
