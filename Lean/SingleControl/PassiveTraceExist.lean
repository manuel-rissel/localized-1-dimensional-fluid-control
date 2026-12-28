module
public import SingleControl.PassiveTraceFlux
public import SingleControl.ConeHeatSlot

/-! Independent smooth input signals admit actual passive packets. -/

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

theorem classical (tube : Tube f A E δ)
    {N : Scalar (interior A) →L[ℝ] H (interior A)}
    (a : Solution (interior A) (s.r^2) N Y (offset s α) (offset s g))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : tsupport g ⊆ s.window) :
    ClassicalFlow A Y (unitSignal s α) s.stop s.r a.flow := by
  have hh := offset_smooth s hg
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (a.joint hh).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
      (fun _ ht => ⟨since_in (s := s) ht.1,closed_fluid tube ht.2⟩)
  · intro x hx
    rw [Solution.flow,since,sub_self]
    exact a.init (offset_off hs).eq_of_nhds (closed_fluid tube hx)
  · exact fun _ ht x _ => (a.smooth hh (since_open (s := s) ht)).differentiable (by simp) x
  · exact fun _ ht x _ => ((a.smooth hh (since_open (s := s) ht)).fderiv_right
      (m := ∞) (by simp)).differentiable (by simp) x
  · intro t ht x hx
    have hd := (a.equation hh (since_open (s := s) ht) hx).comp t
      ((hasDerivAt_id' t).sub_const (s.stop-s.r^2))
    refine hd.congr_deriv ?_
    rw [mul_one,signal_eq,at_time]
    rfl

theorem packet (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    {N : Scalar (interior A) →L[ℝ] H (interior A)} {V : H (interior A)}
    (m : Cone.Passive.Field N Y)
    (hy : ⇑V =ᵐ[volume.restrict (interior A)] fun x => vector (Y x))
    (ha : ContDiff ℝ ∞ α) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hs : tsupport g ⊆ s.window)
    (hα : ∀ t ∈ Flux.times s.stop s.r, |α t| ≤ C/s.r)
    (hw : ∀ t ∈ Flux.times s.stop s.r, ∀ y ∈ frontier A, |g t y| ≤ C/s.r) :
    Nonempty (Packet dom Y V C s α g) := by
  obtain ⟨a⟩ := solve dom (pow_pos s.pos 2) m (shifted s ha) (offset_smooth s hg) (offset_off hs)
  have hb (t) (ht : t ∈ Flux.times s.stop s.r) :
      EqOn (a.flow t) (g t) (frontier A) := by
    rw [← tube.wall_interior]
    exact fun _ hx => a.wall_value ht hx
  refine ⟨⟨a.Q dom hg,a.L dom hg,a.flow,⟨classical tube a hg hs,drift_bound hα,?_⟩,
    a.cont_Q dom hg,a.cont_L dom hg,fun _ ht => a.Q_ae dom hg ht,fun _ ht => a.L_ae dom hg ht,
    hb,fun _ ht => a.trace dom hg ht,a.passive dom hg m hy ha hs⟩⟩
  intro t ht x hx
  rw [hb t ht hx]
  exact hw t ht x hx

end SingleControl.PassiveTrace
