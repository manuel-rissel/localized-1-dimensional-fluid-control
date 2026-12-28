module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.CoastDefs

/-! # Linearized evolution along a smooth Euler arc -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace
open CoreTransportSobolev ViscousProfiles PhysicalQuadratic MixedLinearity

/-- The homogeneous equation, evaluated at every Sobolev order. -/
structure Homogeneous (h : ℝ) (Y Z : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc (0:ℝ) h, Z t ∈ solenoidalFields
  deriv : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h, HasDerivAt (fun s => realize n (Z s))
    (-projectedMixed n (Y t) (Z t) (smooth _) (smooth _) (periodic _) (periodic _)) t

end ControlFoundations.ScalarForcing.Coast
