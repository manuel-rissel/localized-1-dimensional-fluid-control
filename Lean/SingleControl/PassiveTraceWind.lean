module
public import SingleControl.PassiveTraceExist

/-! From the actual prescribed velocity to the smooth multiplier. -/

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
open SingleControl.Pulse.Cartesian.SlotEnergy (Wind)
variable {dom : Domain (interior A) Γ} {V : H (interior A)}


theorem field (hv : Wind V₀) (hY : ContDiff ℝ ∞ Y)
    (hy : ⇑V₀ =ᵐ[μ] fun x => vector (Y x)) : ∃ M : Scalar Ω →L[ℝ] H Ω, Cone.Passive.Field M Y := by
  obtain ⟨N,hN,he⟩ := hv
  refine ⟨N,hY,hN,fun z => ?_⟩
  filter_upwards [he z,hy] with x hx hy'
  rw [hx,hy']

theorem of_wind (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    {V : H (interior A)} (hv : Wind V) (hY : ContDiff ℝ ∞ Y)
    (hy : ⇑V =ᵐ[volume.restrict (interior A)] fun x => vector (Y x))
    (ha : ContDiff ℝ ∞ α) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : tsupport g ⊆ s.window)
    (hα : ∀ t ∈ Flux.times s.stop s.r, |α t| ≤ C/s.r)
    (hw : ∀ t ∈ Flux.times s.stop s.r, ∀ y ∈ frontier A, |g t y| ≤ C/s.r) :
    Nonempty (Packet dom Y V C s α g) := by
  obtain ⟨_,m⟩ := field hv hY hy
  exact packet tube dom m hy ha hg hs hα hw

end SingleControl.PassiveTrace
