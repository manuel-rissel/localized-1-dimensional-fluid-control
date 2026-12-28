module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalSevenActuators
public import FlowAnalysis.LensInteractionDensity

@[expose] public section

/-!
# From available physical translated vortices to actual local universality

The two stationary physical vortices appearing in the lens calculation are
identified with the actual smooth fields used by physical reachability.
Their mixed interaction is therefore available by the proved physical
quadratic theorem, whenever the two translated vortices are available.
The concrete lens-density theorem then applies to the actual available
submodule. No interaction-membership, lens-membership, or density premise
is substituted for this implication.

Availability of the translated vortices remains a visible hypothesis.
This module does not prove the hydrodynamic return application needed to
discharge that hypothesis for the fixed seven actuators.
-/

noncomputable section

namespace FlowAnalysis.PhysicalTranslatedInteractions

open Set MeasureTheory Filter
open RealSmoothSobolev TorusSobolev SmoothSobolev CoreTransportSobolev
open PhysicalQuadratic PhysicalControlReachability TranslatedInteractions
open DistributionVortex KillingRigidity DistributionAffine2D LensRotation
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

/-- The same actual centered periodic vortex, bundled as a physical state. -/
def centeredField {R : ℝ} (hR : 0 < R) (c : Plane) : SmoothField :=
  ⟨centeredVortex 1 R c, centeredVortex_contDiff zero_lt_one hR c,
    centeredVortex_shift 1 R c⟩

@[simp] theorem realize_centeredField (m : ℕ) {R : ℝ} (hR : 0 < R) (c : Plane) :
    realize m (centeredField hR c) = centeredSobolev m hR c := rfl

/-- The stationary-vortex hypothesis is supplied by its actual pressure
identity and the actual Leray projection. -/
theorem centeredField_stationary (m : ℕ) {R : ℝ} (hR : 0 < R)
    (hsmall : 2 * R < 1) (c : Plane) :
    selfConvection m (centeredField hR c) (smooth _) (periodic _) = 0 :=
  PeriodicStationarity.projected_centeredSelfTransport_eq_zero m hR hsmall c

/-- The lens interaction is literally the full projected mixed physical
convection of these two centered fields. -/
theorem projectedMixedInteraction_eq_physical (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (z : Plane) :
    projectedMixedInteraction m a hR η z =
      projectedMixed m (centeredField hR (z - lensDisplacement a R η))
        (centeredField hR (z + lensDisplacement a R η))
        (smooth _) (smooth _) (periodic _) (periodic _) := by
  rw [projectedMixedInteraction_eq_centered]
  rfl

/-- The actual quadratic pulse gives both signs of the literal lens
interaction once its two centered vortices are available. -/
theorem available_projectedMixedInteraction {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) (hν : 0 ≤ ν)
    (a : Circle) {R : ℝ} (hR : 0 < R) (hsmall : 2 * R < 1) (η : ℝ) (z : Plane)
    (hminus : (reachability D m E).Available
      (centeredSobolev m hR (z - lensDisplacement a R η)))
    (hplus : (reachability D m E).Available
      (centeredSobolev m hR (z + lensDisplacement a R η))) :
    (reachability D m E).Available (projectedMixedInteraction m a hR η z) := by
  rw [projectedMixedInteraction_eq_physical]
  exact PhysicalQuadraticControl.available_mixed D m E Φ hΦ hcontinuous hν
    (centeredField hR _) (centeredField hR _) hminus hplus
    (centeredField_stationary m hR hsmall _) (centeredField_stationary m hR hsmall _)

/-- Periodizing the local seed test gives the very same centered vortex;
its Leray projection is removed using its proved divergence condition. -/
theorem forcing_seed_eq_centeredSobolev (m : ℕ) {O : Set Plane} {R : ℝ}
    (hR : 0 < R) (hs : tsupport (Cutoff.smallW R) ⊆ O) :
    SobolevLocalForcing.forcing m O (seedVortexTest R hR hs) =
      centeredSobolev m hR 0 := by
  have he : SobolevLocalForcing.smoothVector O (seedVortexTest R hR hs) =
      centeredSmooth hR 0 := by
    funext i
    apply Subtype.ext
    ext q
    obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
    fin_cases i
    · change (Periodization.periodize 1 (fun p => (Cutoff.smallW R p).1) p : ℂ) =
        ((centeredVortex 1 R 0 p).1 : ℂ)
      simp only [centeredVortex_eq_translate, TranslatedInteractions.translate, sub_zero]
      rfl
    · change (Periodization.periodize 1 (fun p => (Cutoff.smallW R p).2) p : ℂ) =
        ((centeredVortex 1 R 0 p).2 : ℂ)
      simp only [centeredVortex_eq_translate, TranslatedInteractions.translate, sub_zero]
      rfl
  change projection (m : ℝ)
    (SobolevLocalForcing.unprojected m O (seedVortexTest R hR hs)) = _
  rw [SobolevLocalForcing.unprojected_eq_ofSmoothVector, he]
  exact PhysicalPhaseSpace.projection_realize m (centeredField hR 0)
    (centeredVortex_divergence zero_lt_one hR 0)

/-- The actual available submodule contains every projected zero-integral
local test once the fixed seed is available throughout an admissible center
ball. All center and no-cross-image margins are explicit. -/
theorem available_local_zero_integral_of_center_ball {ν : ℝ}
    (D : SmoothFreeEvolution.Data ν) (m : ℕ) (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) (hν : 0 ≤ ν)
    {O : Set Plane} {R r : ℝ} (hO : IsOpen O) (hconn : IsPreconnected O)
    (hR : 0 < R) (hr : 0 < r) (hs : tsupport (Cutoff.smallW R) ⊆ O)
    (hsmall : ∀ e : Entry,
      2 * ((1 + ‖(rotation (spanningRotation e) : Plane →L[ℝ] Plane)‖) * R) < 1)
    (hmargin : ∀ e : Entry, ∀ z ∈ O,
      ‖z‖ + ‖(rotation (spanningRotation e) : Plane →L[ℝ] Plane)‖ * R < r)
    (htranslated : ∀ c ∈ Metric.ball (0 : Plane) r,
      (reachability D m E).Available (centeredSobolev m hR c))
    (v : VectorTests O) (hv : (∫ p, vectorField v p) = 0) :
    (reachability D m E).Available (SobolevLocalForcing.forcing m O v) := by
  let η : ℕ → ℝ := fun n => (R / 8) * (1 / ((n : ℝ) + 1))
  have hη : ∀ n, 0 < η n ∧ η n < R / 4 := by
    intro n
    have hle : η n ≤ R / 8 := by
      dsimp [η]
      rw [mul_one_div]
      exact div_le_self (by positivity) (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    exact ⟨by dsimp [η]; positivity, lt_of_le_of_lt hle (by linarith)⟩
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 8)
  have hstationary : 2 * R < 1 := by
    have h := hsmall .nn
    have hn := norm_nonneg (rotation (spanningRotation .nn) : Plane →L[ℝ] Plane)
    nlinarith
  obtain ⟨hv₀, hv₁⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  apply LensInteractionDensity.projected_zero_mean_test_mem_of_center_ball m hO hconn hR hs hR
    hη hηlim hsmall hmargin (reachability D m E).availableSubmodule
    (reachability D m E).isClosed_available ?_ ?_ v hv₀ hv₁
  · intro e i z hminus hplus
    exact available_projectedMixedInteraction D m E Φ hΦ hcontinuous hν
      (spanningRotation e) hR hstationary (η i) z
      (htranslated _ hminus) (htranslated _ hplus)
  · rw [forcing_seed_eq_centeredSobolev]
    exact htranslated 0 (Metric.mem_ball_self hr)

/-- The same implication for an actual smooth compact planar physical
force, whose spatial integral and support are the ones in the statement. -/
theorem available_smooth_zero_integral_of_center_ball {ν : ℝ}
    (D : SmoothFreeEvolution.Data ν) (m : ℕ) (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) (hν : 0 ≤ ν)
    {O : Set Plane} {R r : ℝ} (hO : IsOpen O) (hconn : IsPreconnected O)
    (hR : 0 < R) (hr : 0 < r) (hs : tsupport (Cutoff.smallW R) ⊆ O)
    (hsmall : ∀ e : Entry,
      2 * ((1 + ‖(rotation (spanningRotation e) : Plane →L[ℝ] Plane)‖) * R) < 1)
    (hmargin : ∀ e : Entry, ∀ z ∈ O,
      ‖z‖ + ‖(rotation (spanningRotation e) : Plane →L[ℝ] Plane)‖ * R < r)
    (htranslated : ∀ c ∈ Metric.ball (0 : Plane) r,
      (reachability D m E).Available (centeredSobolev m hR c))
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hfs : tsupport f ⊆ O) (hzero : (∫ p, f p) = 0) :
    (reachability D m E).Available
      (SobolevLocalForcing.forcing m O (vectorTestOfSmoothCompact hf hc hfs)) :=
  available_local_zero_integral_of_center_ball D m E Φ hΦ hcontinuous hν
    hO hconn hR hr hs hsmall hmargin htranslated _ hzero

/-- A uniform rotation bound in the actual product/max norm. It avoids
silently replacing this norm by the Euclidean norm in the center margins. -/
theorem rotation_opNorm_le_two (a : Circle) :
    ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  have hre : |(a : ℂ).re| ≤ 1 := by
    simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (a : ℂ)
  have him : |(a : ℂ).im| ≤ 1 := by
    simpa only [Circle.norm_coe] using Complex.abs_im_le_norm (a : ℂ)
  have hp₁ : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hp₂ : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  have hmul (c x : ℝ) (hc : |c| ≤ 1) (hx : |x| ≤ ‖p‖) : |c * x| ≤ ‖p‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg x)).trans (by simpa only [one_mul] using hx)
  change ‖LensRotation.rotation a p‖ ≤ 2 * ‖p‖
  rw [LensRotation.rotation_formula, norm_prod_le_iff]
  constructor
  · simp only [Real.norm_eq_abs]
    calc
      _ ≤ |(a : ℂ).re * p.1| + |(a : ℂ).im * p.2| := abs_sub _ _
      _ ≤ ‖p‖ + ‖p‖ := add_le_add (hmul _ _ hre hp₁) (hmul _ _ him hp₂)
      _ = _ := by ring
  · simp only [Real.norm_eq_abs]
    calc
      _ ≤ |(a : ℂ).im * p.1| + |(a : ℂ).re * p.2| := abs_add_le _ _
      _ ≤ ‖p‖ + ‖p‖ := add_le_add (hmul _ _ him hp₁) (hmul _ _ hre hp₂)
      _ = _ := by ring

/-- With the specified radii, every geometric premise of the local-density
application is proved. The remaining dynamical premise is availability of
the fixed seed translated to each center in the radius-a ball. -/
theorem available_local_zero_integral {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (E : Submodule ℝ SmoothField)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible D m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4) (hsmall : 10 * a < 1)
    (htranslated : ∀ c ∈ Metric.ball (0 : Plane) a,
      (reachability D m E).Available (centeredSobolev m hR c))
    (v : VectorTests (Metric.ball (0 : Plane) (a / 2)))
    (hv : (∫ p, vectorField v p) = 0) :
    (reachability D m E).Available
      (SobolevLocalForcing.forcing m (Metric.ball (0 : Plane) (a / 2)) v) := by
  have hs : tsupport (Cutoff.smallW R) ⊆ Metric.ball (0 : Plane) (a / 2) := by
    have he : TranslatedInteractions.translate (0 : Plane) (Cutoff.smallW R) =
        Cutoff.smallW R := by
      funext p
      simp only [TranslatedInteractions.translate, sub_zero]
    have hmargin : ‖(0 : Plane)‖ + R < a / 2 := by rw [norm_zero]; linarith
    have hsupport := translated_seed_tsupport_subset_ball hR (0 : Plane) hmargin
    rw [he] at hsupport
    exact hsupport
  apply available_local_zero_integral_of_center_ball D m E Φ hΦ hcontinuous hν
    Metric.isOpen_ball (convex_ball (0 : Plane) (a / 2)).isPreconnected
    hR ha hs ?_ ?_ htranslated v hv
  · intro e
    have hn := rotation_opNorm_le_two (spanningRotation e)
    nlinarith
  · intro e z hz
    have hz' : ‖z‖ < a / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hn := rotation_opNorm_le_two (spanningRotation e)
    nlinarith

/-- Concrete seven-actuator specialization. Translated-vortex availability
is explicitly assumed, rather than being asserted by this theorem. Given
it, all mixed-generation, lens, moment and local-separation steps are instantiated for the actual seven-actuator physical reachability relation. -/
theorem seven_available_local_zero_integral {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν) (m : ℕ) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4) (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t))
    (htranslated : ∀ c ∈ Metric.ball (0 : Plane) a,
      (PhysicalSevenActuators.system C m ha hR).Available (centeredSobolev m hR c))
    (v : VectorTests (Metric.ball (0 : Plane) (a / 2)))
    (hv : (∫ p, vectorField v p) = 0) :
    (PhysicalSevenActuators.system C m ha hR).Available
      (SobolevLocalForcing.forcing m (Metric.ball (0 : Plane) (a / 2)) v) :=
  available_local_zero_integral C.toFreeData m (PhysicalSevenActuators.physicalSpace ha hR)
    Φ hΦ hcontinuous hν ha hR hRa hsmall htranslated v hv

/-- The preceding result stated for a literal smooth compact physical
force, supported in the local radius-a/2 region and with zero integral. -/
theorem seven_available_smooth_zero_integral {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν) (m : ℕ) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hRa : R = a / 4) (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t))
    (htranslated : ∀ c ∈ Metric.ball (0 : Plane) a,
      (PhysicalSevenActuators.system C m ha hR).Available (centeredSobolev m hR c))
    (f : Plane → Plane) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Metric.ball (0 : Plane) (a / 2)) (hzero : (∫ p, f p) = 0) :
    (PhysicalSevenActuators.system C m ha hR).Available
      (SobolevLocalForcing.forcing m (Metric.ball (0 : Plane) (a / 2))
        (vectorTestOfSmoothCompact hf hc hfs)) :=
  seven_available_local_zero_integral C m hν ha hR hRa hsmall Φ hΦ hcontinuous
    htranslated _ hzero

end FlowAnalysis.PhysicalTranslatedInteractions
