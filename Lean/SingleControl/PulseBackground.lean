module
public import SingleControl.PulseBackgroundBounds
public import SingleControl.ImpulseGeneralSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The physical background from its ambient spatial lift -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (smooth_slice smooth_time wall)
open Planar.WallData (HasTrace read read_ae joint_restrict restrictTo read_derivative joint_read)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {T B l r : ℝ} {β : ℝ → ℝ} {F : ℝ → H Ω}
  {g : Flow}

namespace Ambient

variable (a : Ambient dom T B β F g)

def velocity (g : Flow) (t : ℝ) (x : Plane) := fderiv ℝ (Function.uncurry g) (t,x) (1,0)

include a in
theorem joint : Continuous (fun z : ℝ × Plane => velocity g z.1 z.2) :=
  (a.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

include a in
theorem slice (t : ℝ) : Continuous (velocity g t) :=
  a.joint.comp (continuous_const.prodMk continuous_id)

theorem lift (t : ℝ) (ht : t ∈ Icc 0 T) :
    SmoothLift ((wall dom a.smooth).g t) ((wall dom a.smooth).grad t) B := by
  have hg := smooth_slice a.smooth t
  have hd := (smooth_gradient hg).continuous
  exact ⟨a.positive,(read_bound dom hg.continuous a.positive (a.height t ht)).2,
    (read_bound dom hd a.positive (a.slope t ht)).2,g t,hg,read_ae dom hg.continuous,read_ae dom hd⟩

def background : Background Ω T B β F where
  z := (wall dom a.smooth).g
  D := (wall dom a.smooth).grad
  d := fun t => read dom (a.slice t)
  positive := a.positive
  control := a.control
  amplitude := a.amplitude
  value := fun t ht =>
    (read_bound dom (smooth_slice a.smooth t).continuous a.positive (a.height t ht)).1
  normal := fun t ht => (read_bound dom (smooth_gradient (smooth_slice a.smooth t)).continuous
    a.positive (a.slope t ht)).1
  lift := a.lift
  gradient := (AppendixWall.valid dom a.smooth T).gradient
  speed := (joint_read dom a.slice a.joint).continuousOn
  deriv := fun t _ => read_derivative dom (fun u => (smooth_slice a.smooth u).continuous)
    a.slice a.joint (smooth_time a.smooth) t
  force := a.force
  energy := a.energy

theorem trace (t : ℝ) : HasTrace dom (g t) (a.background.z t) (a.background.D t) := by
  have hg := smooth_slice a.smooth t
  refine ⟨g t,hg,eqOn_refl _ _,?_⟩
  change DirichletGraph (read dom hg.continuous - read dom hg.continuous)
    (read dom (smooth_gradient hg).continuous - read dom (smooth_gradient hg).continuous)
  rw [sub_self,sub_self]
  exact Planar.WallData.zero_dirichlet

/-- Supremum of the time derivative of the prescribed smooth lift on
the closed domain. -/
def speed (t : ℝ) := ‖restrictTo dom (a.slice t)‖

theorem continuous_speed : Continuous a.speed :=
  (joint_restrict dom a.slice a.joint).norm

theorem derivative_bound (t : ℝ) :
    ‖a.background.d t‖ ≤ factor dom * a.speed t := by
  refine factor_norm dom (norm_nonneg _) ?_
  filter_upwards [read_ae dom (a.slice t),ae_restrict_mem dom.isOpen.measurableSet] with x he hx
  change ‖read dom (a.slice t) x‖ ≤ _
  rw [he]
  exact (restrictTo dom (a.slice t)).norm_coe_le_norm (Planar.WallData.point dom hx)

theorem variation (h : (∫ t in Icc l r, factor dom * a.speed t) ≤ B) :
    (∫ t in Icc l r, ‖a.background.d t‖) ≤ B := by
  have hd : Continuous a.background.d := joint_read dom a.slice a.joint
  exact (setIntegral_mono_on (hd.norm.continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul a.continuous_speed).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun t _ => a.derivative_bound t)).trans h

end Ambient
end SingleControl.ImpulseGeneral
