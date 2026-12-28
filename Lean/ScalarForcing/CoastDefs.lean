module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ReferenceStability
public import ControlFoundations.PairedRapid

/-!
# Smooth Euler backgrounds and affine perturbations on `[0,h]`

All fields are on the unit torus. The viscosity parameter has the same
normalization as the smooth free evolution. The operator `viscousSobolev`
is the negative Laplacian.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace PhysicalQuadratic
open CoreTransportSobolev ViscousProfiles

/-- A genuine unforced Euler trajectory at every Sobolev order. -/
structure Euler (h : ℝ) (Y : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc (0:ℝ) h, Y t ∈ solenoidalFields
  deriv : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h, HasDerivAt (fun s => realize n (Y s))
    (-selfConvection n (Y t) (smooth _) (periodic _)) t

/-- The a priori bounds for the linearized equation need only the
spatial norms of a continuous, divergence-free background. -/
structure Background (h : ℝ) (Y : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc (0:ℝ) h, Y t ∈ solenoidalFields
  cont : ∀ n : ℕ, ContinuousOn (fun t => realize n (Y t)) (Icc (0:ℝ) h)

theorem Euler.background {h : ℝ} {Y : ℝ → SmoothField} (hY : Euler h Y) :
    Background h Y :=
  ⟨hY.sol, fun n t ht => (hY.deriv n t ht).continuousAt.continuousWithinAt⟩

/-- The affine perturbation includes the viscosity of the background. -/
structure Affine (ν h : ℝ) (Y V : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc (0:ℝ) h, V t ∈ solenoidalFields
  deriv : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h, HasDerivAt (fun s => realize n (V s))
    ((-ν) • viscousSobolev n (Y t) (smooth _) (periodic _) -
      projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _)) t

end ControlFoundations.ScalarForcing.Coast
