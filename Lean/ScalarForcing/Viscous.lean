module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Coast
public import FlowAnalysis.IntervalHydrodynamicLimit
public import FlowAnalysis.PhysicalHydrodynamicRemainder
public import FlowAnalysis.FiniteSwitchInhomogeneousGronwall

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Coast

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic CoreTransportSobolev ViscousProfiles PhysicalScaling
open HigherEnergyEvolution HigherEnergyForcing DerivativeEnergyNorm
open PhysicalDriftLipschitz PhysicalPulseBounds PhysicalHydrodynamicRemainder
open PeriodicSobolev BoundedDerivative SobolevLens SmoothSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ν h δ : ℝ} {Y V : ℝ → SmoothField} {u : SmoothField}

/-- Exact scaled equation with viscosity and quadratic drift retained. -/
structure Viscous (ν h δ : ℝ) (Y V : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc (0:ℝ) h, V t ∈ solenoidalFields
  deriv : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) h, HasDerivAt (fun s => realize n (V s))
    ((-ν) • viscousSobolev n (Y t) (smooth _) (periodic _) -
      projectedMixed n (Y t) (V t) (smooth _) (smooth _) (periodic _) (periodic _) +
      δ • SmoothFreeEvolution.rhs n ν (V t)) t

end ControlFoundations.ScalarForcing.Coast
