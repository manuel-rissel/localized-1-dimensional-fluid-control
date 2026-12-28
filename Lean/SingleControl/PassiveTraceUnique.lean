module
public import SingleControl.PassiveTraceWind

/-! Any given classical solution has the same Sobolev representative,
gradient and flux. The proof uses only the maximum principle for the difference. -/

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
open SingleControl.Pulse.Cartesian.SlotEnergy (Wind)
variable {dom : Domain (interior A) Γ} {V : H (interior A)}

namespace Packet
variable (q : Packet dom Y V C s α g) (tube : Tube f A E δ)
    (hu : ClassicalFlow A Y (unitSignal s α) s.stop s.r u)
    (hb : ∀ t ∈ Flux.times s.stop s.r, EqOn (u t) (g t) (frontier A))

include tube hu hb in
theorem unique (ht : t ∈ Flux.times s.stop s.r) : EqOn (q.flow t) (u t) A := by
  have hh : ∀ t ∈ Flux.times s.stop s.r, ∀ y ∈ frontier A, |(q.flow-u) t y| ≤ 0 := by
    intro t ht y hy
    simp only [Pi.sub_apply,q.wall t ht hy,hb t ht hy,sub_self,abs_zero,le_refl]
  intro x hx
  exact sub_eq_zero.mp
    (abs_nonpos_iff.mp ((q.path.flow.sub hu).bound tube.compact le_rfl hh ht hx))

include tube hu hb in
theorem identifies (ht : t ∈ Flux.times s.stop s.r) :
    ⇑(q.Q t) =ᵐ[volume.restrict (interior A)] u t := by
  filter_upwards [q.represents _ ht,ae_restrict_mem isOpen_interior.measurableSet]
    with x hx hy
  exact hx.trans (q.unique tube hu hb ht (interior_subset hy))

include tube hu hb in
theorem identifies_gradient (ht : t ∈ s.window) :
    ⇑(q.L t) =ᵐ[volume.restrict (interior A)] Spatial.gradient (u t) := by
  filter_upwards [q.gradient _ ht,ae_restrict_mem isOpen_interior.measurableSet]
    with x hx hy
  have hh : q.flow t =ᶠ[𝓝 x] u t := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y h
    exact q.unique tube hu hb (Ioo_subset_Icc_self ht) (interior_subset h)
  rw [hx,Spatial.gradient,Spatial.gradient,hh.fderiv_eq]

end Packet

theorem of_flow (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    {V : H (interior A)} (hv : Wind V) (hY : ContDiff ℝ ∞ Y)
    (hy : ⇑V =ᵐ[volume.restrict (interior A)] fun x => vector (Y x))
    (ha : ContDiff ℝ ∞ α) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : tsupport g ⊆ s.window)
    (hα : ∀ t ∈ Flux.times s.stop s.r, |α t| ≤ C/s.r)
    (hw : ∀ t ∈ Flux.times s.stop s.r, ∀ y ∈ frontier A, |g t y| ≤ C/s.r)
    (hu : ClassicalFlow A Y (unitSignal s α) s.stop s.r u)
    (hb : ∀ t ∈ Flux.times s.stop s.r, EqOn (u t) (g t) (frontier A)) :
    ∃ q : Packet dom Y V C s α g, q.flow = u := by
  obtain ⟨q⟩ := of_wind tube dom hv hY hy ha hg hs hα hw
  refine ⟨⟨q.Q,q.L,u,⟨hu,drift_bound hα,?_⟩,q.cont_Q,q.cont_L,
    fun _ ht => q.identifies tube hu hb ht,fun _ ht => q.identifies_gradient tube hu hb ht,
    hb,q.trace,q.passive⟩,rfl⟩
  intro t ht x hx
  rw [hb t ht hx]
  exact hw t ht x hx

end SingleControl.PassiveTrace
