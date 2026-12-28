module
public import SingleControl.PassiveTraceRun

/-! Time integration of the physical rate in one slot. -/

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

theorem passive (m : Cone.Passive.Field M Y)
    (hy : ⇑V₀ =ᵐ[μ] fun x => vector (Y x)) (ha : ContDiff ℝ ∞ α)
    (hs : tsupport g ⊆ s.window) :
    PassiveFlux s (a.Q dom hg) (signedDrift α V₀ (a.Q dom hg) - a.L dom hg) := by
  have hc : ContinuousOn (signedDrift α V₀ (a.Q dom hg) - a.L dom hg)
      (Flux.times s.stop s.r) := by
    have he : signedDrift α V₀ (a.Q dom hg) = fun t => α t • M (a.Q dom hg t) :=
      funext fun t => congrArg (α t • ·) (m.term_eq hy _)
    rw [he]
    exact (ha.continuous.continuousOn.smul
      (M.continuous.comp_continuousOn (a.cont_Q dom hg))).sub (a.cont_L dom hg)
  refine ⟨?_,interval_flux (a.cont_Q dom hg) hc ?_,hc.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)⟩
  · rw [Q,since,sub_self]
    exact a.state_zero dom (offset_smooth s hg) (offset_off hs).eq_of_nhds
  · intro t ht q
    have hu := since_open (s := s) ht
    have hd := a.state_time dom (offset_smooth s hg) hu
    have hr := (innerSL ℝ q.val).hasFDerivAt.comp_hasDerivAt t
      (hd.scomp t ((hasDerivAt_id' t).sub_const (s.stop-s.r^2)))
    refine hr.congr_deriv ?_
    rw [one_smul,innerSL_apply_apply,a.rate dom (offset_smooth s hg) m
      (Ioo_subset_Icc_self hu) q,at_time,Pi.sub_apply,signedDrift,m.term_eq hy]
    rfl

end Solution
end SingleControl.PassiveTrace
