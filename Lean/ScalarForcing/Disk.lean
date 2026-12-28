module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothScalarTopology
public import ControlFoundations.ForcedGeometry
public import ControlFoundations.DistributionRigidityLens
public import ControlFoundations.DistributionRigidityPotential
public import ControlFoundations.AdjointSpatial
public import ControlFoundations.LocalLift
public import ControlFoundations.RotationPlane

/-!
# The disk of local stress tests

The chart is translated by the initial center of the small vortex.
Distances use the Euclidean norm expressed via the complex plane. The
support estimate passes to the periodic lift in a fundamental chart.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Disk

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open RotationPlane LocalTorusForcing TorusFourier PhysicalMean LocalLift Periodization

variable {a : ℝ}

/-- The disk of radius a/200 after translating its center to zero. -/
def region (a : ℝ) : Set (ℝ × ℝ) := {p | ‖E p‖ < a/200}

theorem isOpen_region (a : ℝ) : IsOpen (region a) :=
  isOpen_lt (by fun_prop) continuous_const

theorem zero_mem (ha : 0 < a) : (0 : ℝ × ℝ) ∈ region a := by
  change ‖E 0‖ < a/200
  rw [map_zero,norm_zero]
  positivity

theorem isPreconnected_region (_ha : 0 < a) : IsPreconnected (region a) := by
  have he : region a = E ⁻¹' Metric.ball 0 (a/200) := by
    ext p
    simp [region, Metric.mem_ball]
  rw [he]
  exact ((convex_ball (0:ℂ) (a/200)).linear_preimage E.toLinearEquiv.toLinearMap).isPreconnected


theorem small (hs : a < 1/10) : region a ⊆ Metric.closedBall 0 (1/4:ℝ) := by
  intro x hx
  have ht : ‖E x‖ < a/200 := hx
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith [norm_E x]

theorem lift_support (hs : a < 1/10) (F : SmoothField)
    (hF : AdjointSpatial.support F ⊆ toTorus '' region a) :
    tsupport (LocalLift.lift (show (0:ℝ) < 1/4 by norm_num)
      (show (1:ℝ)/4 < 1/3 by norm_num) 0 (F : (ℝ × ℝ) → (ℝ × ℝ))) ⊆ region a := by
  intro x hx
  have hr : (0:ℝ) < 1/4 := by norm_num
  have hrR : (1:ℝ)/4 < 1/3 := by norm_num
  have hb := lift_tsupport_subset_ball hr hrR 0 F hx
  rw [Metric.mem_ball,dist_zero_right] at hb
  have hh : x ∈ tsupport (F : (ℝ × ℝ) → (ℝ × ℝ)) := by
    refine closure_mono ?_ hx
    intro p hp he
    exact hp (by simp only [LocalLift.lift,he,smul_zero])
  obtain ⟨y,hy,he⟩ := hF (AdjointSpatial.support_lift F hh)
  have hyb := small hs hy
  rw [Metric.mem_closedBall,dist_zero_right] at hyb
  obtain ⟨n,rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles x y).mp he.symm
  have heq : n = 0 := by
    apply shift_index_zero_of_norm_lt zero_lt_one
    have hn := norm_sub_le (y + shift 1 n) y
    rw [add_sub_cancel_left] at hn
    linarith
  simpa [heq] using hy

end ControlFoundations.ScalarForcing.Disk
