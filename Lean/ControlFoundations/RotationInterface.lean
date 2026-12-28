module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.Profiles
public import FlowAnalysis.PhysicalAffineReference

/-!
# Transport of an available increment by a stationary background

This is the interface between the hydrodynamic return and the rotation
geometry. The background is stationary and its negative Laplacian is in
the kernel of the Euler linearization. Availability is required only of
the background and of the initial increment.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RotationInterface

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic ViscousProfiles

abbrev Plane := ℝ × ℝ

def TransportAvailable (m : ℕ) (S : Reachability (Sobolev (m : ℝ))) : Prop :=
  ∀ (Y : SmoothField) (W : ℝ → SmoothField) (κ : ℝ),
  Y ∈ solenoidalFields →
  (∀ n : ℕ, selfConvection n Y (smooth _) (periodic _) = 0) →
  (∀ n : ℕ, projectedMixed n Y (PhysicalAffineReference.laplacian Y)
    (smooth _) (smooth _) (periodic _) (periodic _) = 0) →
  S.Available (realize m Y) →
  S.Available (realize m (W 0)) →
  (∀ s ∈ Icc (0 : ℝ) 1, W s ∈ solenoidalFields) →
  (∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun t => realize n (W t))
      (-projectedMixed n (κ • Y : SmoothField) (W s)
        (smooth _) (smooth _) (periodic _) (periodic _)) s) →
  S.Available (realize m (W 1))

end ControlFoundations.RotationInterface
