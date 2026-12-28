module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.LocalInteraction

/-!
# The sum of two translated seed vortices

The circular profiles can produce a sum of two small vortices without
producing either summand separately. Both summands have zero mean. Their
angular moments are positive and invariant under translation, so their
sum removes the rotational annihilator in local force generation.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.LocalSeeds

open Set Filter MeasureTheory FlowAnalysis
open RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalControlReachability
open TranslatedInteractions PhysicalTranslatedInteractions
open KillingRigidity DistributionAffine2D DistributionVortex
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem translated_compact {R : ℝ} (hR : 0 < R) (c : Plane) :
    HasCompactSupport (translate c (Cutoff.smallW R)) := by
  convert (Cutoff.smallW_hasCompactSupport hR).comp_homeomorph (Homeomorph.addRight (-c)) using 1
  funext p
  change Cutoff.smallW R (p - c) = Cutoff.smallW R (p + -c)
  rw [sub_eq_add_neg]

/-- A translated vortex bundled as a local vector test; the support
assumption concerns the entire vortex, including its boundary. -/
def seed {O : Set Plane} {R : ℝ} (hR : 0 < R) (c : Plane)
    (hs : tsupport (translate c (Cutoff.smallW R)) ⊆ O) : VectorTests O :=
  vectorTestOfSmoothCompact (translate_contDiff c (Cutoff.smallW_contDiff R))
    (translated_compact hR c) hs

theorem seed_means {O : Set Plane} {R : ℝ} (hR : 0 < R) (c : Plane)
    (hs : tsupport (translate c (Cutoff.smallW R)) ⊆ O) :
    integralFunctional O (seed hR c hs).1 = 0 ∧
      integralFunctional O (seed hR c hs).2 = 0 := by
  constructor
  · change (∫ p : Plane, (Cutoff.smallW R (p - c)).1) = 0
    rw [integral_sub_right_eq_self (fun p : Plane => (Cutoff.smallW R p).1) c]
    exact (VortexMoments.seed_component_integrals_zero R).1
  · change (∫ p : Plane, (Cutoff.smallW R (p - c)).2) = 0
    rw [integral_sub_right_eq_self (fun p : Plane => (Cutoff.smallW R p).2) c]
    exact (VortexMoments.seed_component_integrals_zero R).2

/-- Translation does not change the angular moment because the ordinary
mean of the vortex is zero. -/
theorem seed_angularMoment {O : Set Plane} {R : ℝ} (hR : 0 < R) (c : Plane)
    (hs : tsupport (translate c (Cutoff.smallW R)) ⊆ O) :
    LocalForcing.angularMoment (seed hR c hs) = ∫ p, VortexMoments.angularDensity R p := by
  have h1 := integrable_linear_mul_test (ContinuousLinearMap.fst ℝ ℝ ℝ) (seed hR c hs).2
  have h2 := integrable_linear_mul_test (ContinuousLinearMap.snd ℝ ℝ ℝ) (seed hR c hs).1
  change Integrable (fun p : Plane => p.1 * (Cutoff.smallW R (p - c)).2) at h1
  change Integrable (fun p : Plane => p.2 * (Cutoff.smallW R (p - c)).1) at h2
  change (∫ p : Plane, p.1 * (Cutoff.smallW R (p - c)).2) -
    (∫ p : Plane, p.2 * (Cutoff.smallW R (p - c)).1) = _
  rw [← integral_sub h1 h2, ← integral_add_right_eq_self _ c]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
  have e : (fun p : Plane => (p.1 + c.1) * (Cutoff.smallW R p).2 -
      (p.2 + c.2) * (Cutoff.smallW R p).1) =
      (fun p : Plane => (-c.2 - 1 * p.2) * (Cutoff.smallW R p).1 +
        (c.1 + 1 * p.1) * (Cutoff.smallW R p).2) := by
    funext p
    ring
  rw [e, VortexMoments.rigid_pairing_integral hR, one_mul]

theorem seed_angularMoment_pos {O : Set Plane} {R : ℝ} (hR : 0 < R) (c : Plane)
    (hs : tsupport (translate c (Cutoff.smallW R)) ⊆ O) :
    0 < LocalForcing.angularMoment (seed hR c hs) := by
  rw [seed_angularMoment]
  exact VortexMoments.angular_moment_pos hR

/-- Periodization of the local seed gives exactly the corresponding
physical field in the Fourier Sobolev space. -/
theorem forcing_seed (m : ℕ) {O : Set Plane} {R : ℝ} (hR : 0 < R) (c : Plane)
    (hs : tsupport (translate c (Cutoff.smallW R)) ⊆ O) :
    SobolevLocalForcing.forcing m O (seed hR c hs) = realize m (centeredField hR c) := by
  have he : SobolevLocalForcing.smoothVector O (seed hR c hs) = centeredSmooth hR c := by
    funext i
    apply Subtype.ext
    ext q
    obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
    fin_cases i <;> rfl
  change projection (m : ℝ) (SobolevLocalForcing.unprojected m O (seed hR c hs)) = _
  rw [SobolevLocalForcing.unprojected_eq_ofSmoothVector, he]
  exact PhysicalPhaseSpace.projection_realize m (centeredField hR c)
    (centeredVortex_divergence zero_lt_one hR c)

theorem angularMoment_add {O : Set Plane} (v w : VectorTests O) :
    LocalForcing.angularMoment (v + w) =
      LocalForcing.angularMoment v + LocalForcing.angularMoment w := by
  simp only [LocalForcing.angularMoment, Prod.fst_add, Prod.snd_add, map_add]
  ring

/-- The sum of the two local vortices satisfies all moment conditions
needed by local universality, irrespective of their centers. -/
theorem pair_moments {O : Set Plane} {R : ℝ} (hR : 0 < R) (c d : Plane)
    (hc : tsupport (translate c (Cutoff.smallW R)) ⊆ O)
    (hd : tsupport (translate d (Cutoff.smallW R)) ⊆ O) :
    integralFunctional O (seed hR c hc + seed hR d hd).1 = 0 ∧
      integralFunctional O (seed hR c hc + seed hR d hd).2 = 0 ∧
      LocalForcing.angularMoment (seed hR c hc + seed hR d hd) ≠ 0 := by
  refine ⟨?_, ?_, ne_of_gt ?_⟩
  · simp only [Prod.fst_add, map_add, (seed_means hR c hc).1, (seed_means hR d hd).1,
      add_zero]
  · simp only [Prod.snd_add, map_add, (seed_means hR c hc).2, (seed_means hR d hd).2,
      add_zero]
  · rw [angularMoment_add]
    exact add_pos (seed_angularMoment_pos hR c hc) (seed_angularMoment_pos hR d hd)

theorem forcing_pair (m : ℕ) {O : Set Plane} {R : ℝ} (hR : 0 < R) (c d : Plane)
    (hc : tsupport (translate c (Cutoff.smallW R)) ⊆ O)
    (hd : tsupport (translate d (Cutoff.smallW R)) ⊆ O) :
    SobolevLocalForcing.forcing m O (seed hR c hc + seed hR d hd) =
      realize m (centeredField hR c + centeredField hR d) := by
  rw [map_add, forcing_seed, forcing_seed, map_add]

end ControlFoundations.LocalSeeds
