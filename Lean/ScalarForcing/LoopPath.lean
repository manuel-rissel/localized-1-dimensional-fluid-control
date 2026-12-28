module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationEquations
public import ControlFoundations.RotationDistances
public import ControlFoundations.AdjointMean
public import ControlFoundations.AdjointReference
public import FlowAnalysis.FlowSobolevGenerator

/-!
# A periodic Euler solution for the single actuator

All rotations below take place inside the coordinate ball. In particular
we rotate the centers in the physical plane and periodize the profiles.
We work simultaneously at every natural Sobolev order.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic MixedLinearity SobolevProductEstimates
open PhysicalMean AdjointMean RotationPlane RotationDistances CircularReduction
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 750000

variable {a : ℝ}

/-- One medium vortex and one small vortex. -/
def rotF (ha : 0 < a) (t : ℝ) : SmoothField :=
  RotationEquations.moving ha (anchor a t) (center a t)

/-- The Euler solution, on the unit-period chart. -/
def rotW (ha : 0 < a) (t : ℝ) : SmoothField :=
  Profiles.profile ha 0 + rotF ha t

/-- Angle derivative of the composite as an actual smooth velocity. -/
def rotD (ha : 0 < a) (t : ℝ) : SmoothField :=
  -LinearizedVorticityOperator.mixed (Profiles.profile ha 0) (rotF ha t)

@[simp] theorem rotF_zero (ha : 0 < a) : rotF ha 0 = Profiles.profile ha 1 := by
  rw [rotF, anchor_zero, center_zero]
  rfl

@[simp] theorem rotW_zero (ha : 0 < a) :
    rotW ha 0 = Profiles.profile ha 0 + Profiles.profile ha 1 := by
  rw [rotW,rotF_zero]

theorem rotF_periodic (ha : 0 < a) : Function.Periodic (rotF ha) (2 * Real.pi) := by
  intro t
  unfold rotF anchor CircularReduction.center
  rw [Circle.periodic_exp t]

theorem rotW_periodic (ha : 0 < a) : Function.Periodic (rotW ha) (2 * Real.pi) := by
  intro t
  rw [rotW,rotW,rotF_periodic ha t]

theorem rotD_periodic (ha : 0 < a) : Function.Periodic (rotD ha) (2 * Real.pi) := by
  intro t
  rw [rotD,rotD,rotF_periodic ha t]

theorem rotF_solenoidal (ha : 0 < a) (t : ℝ) : rotF ha t ∈ solenoidalFields :=
  Profiles.composite_solenoidal _ _ _ _

theorem rotW_solenoidal (ha : 0 < a) (t : ℝ) : rotW ha t ∈ solenoidalFields :=
  solenoidalFields.add_mem (Profiles.profile_solenoidal ha 0) (rotF_solenoidal ha t)

theorem rotD_solenoidal (ha : 0 < a) (t : ℝ) : rotD ha t ∈ solenoidalFields :=
  solenoidalFields.neg_mem (LinearizedVorticityOperator.mixed_divergence _ _)

theorem rotF_mean_zero (ha : 0 < a) (t : ℝ) : physicalMean (rotF ha t) = 0 :=
  Profiles.composite_mean_zero _ _ _ _

theorem rotW_mean_zero (ha : 0 < a) (t : ℝ) : physicalMean (rotW ha t) = 0 := by
  change average (Profiles.profile ha 0 + rotF ha t) = 0
  rw [map_add,show average (Profiles.profile ha 0) = 0 from Profiles.profile_mean_zero ha 0,
    show average (rotF ha t) = 0 from rotF_mean_zero ha t,add_zero]

theorem rotD_mean_zero (ha : 0 < a) (t : ℝ) : physicalMean (rotD ha t) = 0 := by
  change average (rotD ha t) = 0
  rw [rotD,map_neg,neg_eq_zero]
  exact LinearizedVorticityOperator.mixed_mean_zero _ _
    (Profiles.profile_solenoidal ha 0) (rotF_solenoidal ha t)

theorem rotF_stationary (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (t : ℝ) :
    selfConvection n (rotF ha t) (smooth _) (periodic _) = 0 :=
  rotated_stationary n ha hs t

theorem realize_rotD (ha : 0 < a) (n : ℕ) (t : ℝ) :
    realize n (rotD ha t) =
      -RotationEquations.mixed n (Profiles.profile ha 0) (rotF ha t) := by
  rw [rotD,map_neg,LinearizedVorticityOperator.realize_mixed]
  rfl

theorem rotF_deriv (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize n (rotF ha r)) (realize n (rotD ha t)) t := by
  have hc := norm_anchor ha 0
  have hd := norm_center ha 0
  rw [anchor_zero] at hc
  rw [center_zero] at hd
  have H := RotationEquations.outer ha hs _ _ hc hd 1
  simp only [one_smul,orbit,one_mul,zero_add,sub_zero] at H
  rw [realize_rotD]
  exact H n t

theorem rotW_tangent (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize n (rotW ha r)) (realize n (rotD ha t)) t := by
  simp only [rotW,map_add]
  exact (rotF_deriv ha hs n t).const_add _

theorem rotW_rhs (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (t : ℝ) :
    realize n (rotD ha t) = -selfConvection n (rotW ha t) (smooth _) (periodic _) := by
  let A := Profiles.profile ha 0
  have h : selfConvection n (rotW ha t) (smooth _) (periodic _) =
      selfConvection n A (smooth _) (periodic _) + RotationEquations.mixed n A (rotF ha t) +
      selfConvection n (rotF ha t) (smooth _) (periodic _) :=
    selfConvection_add n A (rotF ha t) (smooth _) (smooth _) (periodic _) (periodic _)
  have hA : selfConvection n A (smooth _) (periodic _) = 0 :=
    Stationarity.profile_stationary n ha hs 0
  rw [h,hA,rotF_stationary ha hs,zero_add,add_zero,realize_rotD]

/-- Euler's equation for the nonlinear periodic orbit. -/
theorem rotW_deriv (ha : 0 < a) (hs : a < 1/10) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => realize n (rotW ha r))
      (-selfConvection n (rotW ha t) (smooth _) (periodic _)) t := by
  rw [← rotW_rhs ha hs]
  exact rotW_tangent ha hs n t

end ControlFoundations.ScalarForcing
