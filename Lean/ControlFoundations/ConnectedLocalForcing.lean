module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.CenterPropagation
public import ControlFoundations.LocalSeeds

/-!
# From a connected family of moved profiles to local physical forcing

The common part of the moved profile may depend on its angular parameter.
Connected propagation first isolates each small vortex. The physical
quadratic extension, lens concentration, and local separation theorems then
give every mean-free local force. All fields and reachability relations in
these statements are the existing physical Navier--Stokes objects.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ConnectedLocalForcing

open Set Filter MeasureTheory FlowAnalysis
open RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalControlReachability
open TranslatedInteractions PhysicalTranslatedInteractions
open KillingRigidity DistributionAffine2D DistributionVortex LensRotation
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

variable {C : Type*} [TopologicalSpace C] [PreconnectedSpace C]

/-- Individual centered vortices are available once the moved profiles
have a common additional part on each center ball, and one pair sum is
available. No stationarity of that common part is required here. -/
theorem available_centered {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField) {R : ℝ} (hR : 0 < R)
    (center : C → Plane) (hc : Continuous center) (r : ℝ) (hr : 0 < r)
    (hlocal : ∀ x : C, ∃ c : SmoothField, ∀ z ∈ Metric.ball (center x) r,
      (reachability D m E).Available (realize m (c + centeredField hR z)))
    (a b : C)
    (hsum : (reachability D m E).Available
      (realize m (centeredField hR (center a) + centeredField hR (center b))))
    (x : C) (z : Plane) (hz : z ∈ Metric.ball (center x) r) :
    (reachability D m E).Available (centeredSobolev m hR z) := by
  apply CenterPropagation.mem_near_connected_family (reachability D m E).availableSubmodule
    (centeredSobolev m hR) center hc r hr ?_ a b ?_ x z hz
  · intro y
    obtain ⟨c, h⟩ := hlocal y
    refine ⟨realize m c, fun z hz => ?_⟩
    simpa only [Reachability.mem_availableSubmodule, map_add, realize_centeredField] using h z hz
  · simpa only [Reachability.mem_availableSubmodule, map_add, realize_centeredField] using hsum

/-- Local force generation in a connected open subset of one of the
center balls. All geometric restrictions concern genuine supports or the
two explicit lens centers. The seed can be centered at any point of O. -/
theorem available_local_forcing {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) (hν : 0 ≤ ν)
    {R : ℝ} (hR : 0 < R) (hsmallR : 2 * R < 1)
    (center : C → Plane) (hc : Continuous center) (r : ℝ) (hr : 0 < r)
    (hlocal : ∀ x : C, ∃ c : SmoothField, ∀ z ∈ Metric.ball (center x) r,
      (reachability D m E).Available (realize m (c + centeredField hR z)))
    (a b : C)
    (hsum : (reachability D m E).Available
      (realize m (centeredField hR (center a) + centeredField hR (center b))))
    (x : C) {O : Set Plane} (hO : IsOpen O) (hconn : IsPreconnected O) (hne : O.Nonempty)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) R (η i) < 1)
    (hcenters : ∀ e : Entry, ∀ i, ∀ z ∈ O,
      z - lensDisplacement (spanningRotation e) R (η i) ∈ Metric.ball (center x) r ∧
      z + lensDisplacement (spanningRotation e) R (η i) ∈ Metric.ball (center x) r)
    (s : Plane) (hs : s ∈ Metric.ball (center x) r)
    (hseed : tsupport (translate s (Cutoff.smallW R)) ⊆ O)
    (v : VectorTests O)
    (hv0 : integralFunctional O v.1 = 0) (hv1 : integralFunctional O v.2 = 0) :
    (reachability D m E).Available (SobolevLocalForcing.forcing m O v) := by
  have hcenter (z : Plane) (hz : z ∈ Metric.ball (center x) r) :
      (reachability D m E).Available (realize m (centeredField hR z)) :=
    available_centered D m E hR center hc r hr hlocal a b hsum x z hz
  apply LocalInteraction.available_local_forcing D m E Φ hΦ hcontinuous hν
    hO hconn hne hR hsmallR hadmissible hηlim hsmall ?_
    (LocalSeeds.seed hR s hseed) (LocalSeeds.seed_means hR s hseed).1
    (LocalSeeds.seed_means hR s hseed).2
    (ne_of_gt (LocalSeeds.seed_angularMoment_pos hR s hseed)) ?_ v hv0 hv1
  · intro e i z hz
    obtain ⟨hminus, hplus⟩ := hcenters e i z hz
    refine ⟨centeredField hR (z - lensDisplacement (spanningRotation e) R (η i)),
      centeredField hR (z + lensDisplacement (spanningRotation e) R (η i)),
      hcenter _ hminus, hcenter _ hplus,
      centeredField_stationary m hR hsmallR _, centeredField_stationary m hR hsmallR _, rfl⟩
  · rw [LocalSeeds.forcing_seed]
    exact hcenter s hs

end ControlFoundations.ConnectedLocalForcing
