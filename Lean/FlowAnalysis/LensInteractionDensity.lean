module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LensBochner
public import FlowAnalysis.LensLocalDensity
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Local density from actual translated mixed interactions

An actual Sobolev Bochner integral turns translated mixed-interaction
membership into the lens-field membership required by `LensLocalDensity`.
The three concrete lens orientations therefore generate every projected
local zero-integral test, after adding the actual seed vortex and taking a
closed real linear span.

This is a static density theorem for actual fields. It contains no claim
that Navier--Stokes controls generate the translated interactions. The
center-set variants keep the admissible center geometry explicit. A center
lying in a set does not imply that the entire vortex support lies there.
The global periodic fields in the generating family can also extend beyond
the test region, so only the asserted local-image inclusion is claimed.
-/

noncomputable section

namespace FlowAnalysis.LensInteractionDensity

open Set Filter MeasureTheory
open KillingRigidity DistributionAffine2D DistributionVortex
open TorusFourier TorusSobolev LensRotation TranslatedInteractions
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

/-- Actual translated mixed transport on the scalar-test support suffices
to generate the three lens families and then every local mean-zero test. -/
theorem projected_zero_mean_test_mem_of_interactions (m : ℕ)
    {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hinteraction : ∀ e : Entry, ∀ i, ∀ z ∈ O,
      projectedMixedInteraction m (spanningRotation e) hρ (η i) z ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : SobolevLocalForcing.forcing m O v ∈ M := by
  apply LensLocalDensity.projected_zero_mean_test_mem_of_lens m hO hconn hR hs hρ
    hadmissible hηlim M hM ?_ hseed v hv₀ hv₁
  intro e φ i
  apply LensBochner.projectedLens_mem_of_interactions m (spanningRotation e) hρ (η i)
    (hsmall e i) φ.property.1 ((φ : SchwartzMap Plane ℝ).smooth ⊤) M hM
  intro z hz
  exact hinteraction e i z (φ.property.2 (subset_tsupport _ hz))

/-- The physical vector integral is precisely the two mean conditions in
the local universality argument. -/
theorem projected_zero_integral_test_mem_of_interactions (m : ℕ)
    {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hinteraction : ∀ e : Entry, ∀ i, ∀ z ∈ O,
      projectedMixedInteraction m (spanningRotation e) hρ (η i) z ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv : (∫ p, vectorField v p) = 0) :
    SobolevLocalForcing.forcing m O v ∈ M := by
  obtain ⟨hv₀, hv₁⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  exact projected_zero_mean_test_mem_of_interactions m hO hconn hR hs hρ
    hadmissible hηlim hsmall M hM hinteraction hseed v hv₀ hv₁

/-- The same static local density statement for a raw smooth compactly
supported planar force, with its actual integral and actual support. -/
theorem smooth_zero_integral_image_mem_of_interactions (m : ℕ)
    {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hinteraction : ∀ e : Entry, ∀ i, ∀ z ∈ O,
      projectedMixedInteraction m (spanningRotation e) hρ (η i) z ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hfs : tsupport f ⊆ O) (hzero : (∫ p, f p) = 0) :
    SobolevLocalForcing.forcing m O (vectorTestOfSmoothCompact hf hc hfs) ∈ M := by
  apply projected_zero_integral_test_mem_of_interactions m hO hconn hR hs hρ
    hadmissible hηlim hsmall M hM hinteraction hseed
  simpa only [vectorField_vectorTestOfSmoothCompact] using hzero

/-- A region of admissible centers is separate from the region of scalar
test supports. Both genuine vortex centers must lie in that region. -/
theorem projected_zero_mean_test_mem_of_admissible_centers (m : ℕ)
    {O C : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1)
    (hcenters : ∀ e : Entry, ∀ i, ∀ z ∈ O,
      z - lensDisplacement (spanningRotation e) ρ (η i) ∈ C ∧
      z + lensDisplacement (spanningRotation e) ρ (η i) ∈ C)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hinteraction : ∀ e : Entry, ∀ i, ∀ z : Plane,
      z - lensDisplacement (spanningRotation e) ρ (η i) ∈ C →
      z + lensDisplacement (spanningRotation e) ρ (η i) ∈ C →
      projectedMixedInteraction m (spanningRotation e) hρ (η i) z ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : SobolevLocalForcing.forcing m O v ∈ M := by
  apply projected_zero_mean_test_mem_of_interactions m hO hconn hR hs hρ
    hadmissible hηlim hsmall M hM ?_ hseed v hv₀ hv₁
  intro e i z hz
  exact hinteraction e i z (hcenters e i z hz).1 (hcenters e i z hz).2

/-- Uniform margins suffice for every lens thickness. The operator norms
are retained because the plane carries the product norm. The ball is a
region of admissible centers, not an assertion about full vortex supports. -/
theorem projected_zero_mean_test_mem_of_center_ball (m : ℕ)
    {O : Set Plane} {R ρ r : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry,
      2 * ((1 + ‖(rotation (spanningRotation e) : Plane →L[ℝ] Plane)‖) * ρ) < 1)
    (hmargin : ∀ e : Entry, ∀ z ∈ O,
      ‖z‖ + ‖(rotation (spanningRotation e) : Plane →L[ℝ] Plane)‖ * ρ < r)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hinteraction : ∀ e : Entry, ∀ i, ∀ z : Plane,
      z - lensDisplacement (spanningRotation e) ρ (η i) ∈ Metric.ball (0 : Plane) r →
      z + lensDisplacement (spanningRotation e) ρ (η i) ∈ Metric.ball (0 : Plane) r →
      projectedMixedInteraction m (spanningRotation e) hρ (η i) z ∈ M)
    (hseed : SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈ M)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) : SobolevLocalForcing.forcing m O v ∈ M := by
  apply projected_zero_mean_test_mem_of_admissible_centers m hO hconn hR hs hρ
    hadmissible hηlim ?_ ?_ M hM hinteraction hseed v hv₀ hv₁
  · intro e i
    exact (mul_le_mul_of_nonneg_left
      (PeriodicVortices.packetRadius_le_uniform (spanningRotation e) hρ
        (hadmissible i).1 (hadmissible i).2) (by norm_num)).trans_lt (hsmall e)
  · intro e i z hz
    exact centers_mem_ball_uniform (spanningRotation e) hρ
      (hadmissible i).1 (hadmissible i).2 z (hmargin e z hz)

/-- The generating set consists of the actual seed and actual translated,
unnormalized projected mixed interactions, with translation centers in O. -/
def generators (m : ℕ) {O : Set Plane} {R ρ : ℝ}
    (hR : 0 < R) (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} (η : ι → ℝ) : Set (Sobolev (m : ℝ)) :=
  insert (SobolevLocalForcing.forcing m O (seedVortexTest R hR hs))
    {w | ∃ (e : Entry) (i : ι) (z : Plane), z ∈ O ∧
      w = projectedMixedInteraction m (spanningRotation e) hρ (η i) z}

/-- The actual H^m closure of the finite real span of the displayed family. -/
def generatedClosedSubmodule (m : ℕ) {O : Set Plane} {R ρ : ℝ}
    (hR : 0 < R) (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} (η : ι → ℝ) : Submodule ℝ (Sobolev (m : ℝ)) :=
  (Submodule.span ℝ (generators m hR hs hρ η)).topologicalClosure

theorem seed_mem_generated (m : ℕ) {O : Set Plane} {R ρ : ℝ}
    (hR : 0 < R) (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} (η : ι → ℝ) :
    SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) ∈
      generatedClosedSubmodule m hR hs hρ η :=
  (Submodule.span ℝ (generators m hR hs hρ η)).le_topologicalClosure
    (Submodule.subset_span (Or.inl rfl))

theorem interaction_mem_generated (m : ℕ) {O : Set Plane} {R ρ : ℝ}
    (hR : 0 < R) (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} (η : ι → ℝ) (e : Entry) (i : ι) (z : Plane) (hz : z ∈ O) :
    projectedMixedInteraction m (spanningRotation e) hρ (η i) z ∈
      generatedClosedSubmodule m hR hs hρ η :=
  (Submodule.span ℝ (generators m hR hs hρ η)).le_topologicalClosure
    (Submodule.subset_span (Or.inr ⟨e, i, z, hz, rfl⟩))

/-- Static density with no supplied generator-membership hypothesis: every
local mean-zero test lies in the actual closed span of the concrete family. -/
theorem projected_zero_mean_test_mem_generated (m : ℕ)
    {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) :
    SobolevLocalForcing.forcing m O v ∈ generatedClosedSubmodule m hR hs hρ η :=
  projected_zero_mean_test_mem_of_interactions m hO hconn hR hs hρ
    hadmissible hηlim hsmall (generatedClosedSubmodule m hR hs hρ η)
    (Submodule.isClosed_topologicalClosure _)
    (fun e i z hz => interaction_mem_generated m hR hs hρ η e i z hz)
    (seed_mem_generated m hR hs hρ η) v hv₀ hv₁

/-- The closure of the entire projected local zero-mean image is contained
in the concrete interaction span. No reverse inclusion into the local
image is asserted: the periodic interactions need not be supported in O. -/
theorem zeroMean_image_closure_le_generated (m : ℕ)
    {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1) :
    (Submodule.map (SobolevLocalForcing.forcing m O)
      (LocalUniversality.zeroMeanSubmodule O)).topologicalClosure ≤
      generatedClosedSubmodule m hR hs hρ η := by
  apply Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  obtain ⟨hv₀, hv₁⟩ := (LocalUniversality.mem_zeroMeanSubmodule v).mp hv
  exact projected_zero_mean_test_mem_generated m hO hconn hR hs hρ
    hadmissible hηlim hsmall v hv₀ hv₁

/-- Every positive H^m accuracy is attained by an element of the finite
real linear span. This is an approximation of actual Sobolev fields. -/
theorem exists_span_approximation (m : ℕ)
    {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Submodule.span ℝ (generators m hR hs hρ η),
      ‖SobolevLocalForcing.forcing m O v - w‖ < ε := by
  have hv := projected_zero_mean_test_mem_generated m hO hconn hR hs hρ
    hadmissible hηlim hsmall v hv₀ hv₁
  change SobolevLocalForcing.forcing m O v ∈
    closure (Submodule.span ℝ (generators m hR hs hρ η) : Set (Sobolev (m : ℝ))) at hv
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
  exact ⟨w, hw, by simpa only [dist_eq_norm] using hdist⟩

/-- An explicit finite sum of concrete generator fields gives any positive
Sobolev accuracy. The coefficients are real and no infinite series is used. -/
theorem exists_finite_sum_approximation (m : ℕ)
    {O : Set Plane} {R ρ : ℝ}
    (hO : IsOpen O) (hconn : IsPreconnected O) (hR : 0 < R)
    (hs : tsupport (Cutoff.smallW R) ⊆ O) (hρ : 0 < ρ)
    {ι : Type*} {l : Filter ι} [NeBot l] {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < ρ / 4) (hηlim : Tendsto η l (𝓝 0))
    (hsmall : ∀ e : Entry, ∀ i,
      2 * PeriodicVortices.packetRadius (spanningRotation e) ρ (η i) < 1)
    (v : VectorTests O) (hv₀ : integralFunctional O v.1 = 0)
    (hv₁ : integralFunctional O v.2 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Sobolev (m : ℝ) → ℝ) (s : Finset (Sobolev (m : ℝ))),
      (s : Set (Sobolev (m : ℝ))) ⊆ generators m hR hs hρ η ∧
      ‖SobolevLocalForcing.forcing m O v - ∑ w ∈ s, c w • w‖ < ε := by
  obtain ⟨w, hw, hεw⟩ := exists_span_approximation m hO hconn hR hs hρ
    hadmissible hηlim hsmall v hv₀ hv₁ hε
  obtain ⟨c, s, hsg, _, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hw
  refine ⟨c, s, hsg, ?_⟩
  simpa only [hsum] using hεw

end FlowAnalysis.LensInteractionDensity
