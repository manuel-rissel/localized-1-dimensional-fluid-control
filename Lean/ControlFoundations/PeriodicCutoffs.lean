module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RadialCutoffs
public import FlowAnalysis.ActuatorMean
public import FlowAnalysis.CoreProfileExpansion

/-!
# Stationarity and mean for both physical cutoff ratios

Specialization of the compact radial primitive and periodization proof in
FlowAnalysis.LargePeriodicStationarity to the two smooth functions of q above.
The Boolean parameter selects the outer field (true) or a medium field (false).
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PeriodicCutoffs
open FlowAnalysis ControlFoundations.RadialCutoffs
open Set MeasureTheory PhysicalStress Periodization PeriodicVortices VortexTransport
open TranslatedInteractions PeriodicStationarity TorusSmooth TorusFourier SmoothSobolev TorusSobolev

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry


theorem largeV_centered_divergence (o : Bool) {a : ℝ} (ha : 0 < a) (p : Plane) :
    divergence (largeV o a 0 0) p = 0 := by
  rw [VortexTransport.divergence_eq_slices ((largeV_contDiff o ha 0 0).differentiable (by simp) p)]
  simpa only [largeV, sub_zero, Radial.radialX, Radial.radialY] using
    Radial.radial_divergence_zero
      ((rho_contDiff o ha).differentiable (by simp) (p.1 ^ 2 + p.2 ^ 2))

theorem largeV_divergence (o : Bool) {a : ℝ} (ha : 0 < a) (c p : Plane) :
    divergence (largeV o a c.1 c.2) p = 0 := by
  have heq : largeV o a c.1 c.2 = fun q => largeV o a 0 0 (q + -c) := by
    funext q
    simp only [largeV, Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg,
      sub_eq_add_neg, neg_zero, add_zero]
  rw [heq, VortexTransport.divergence_translate]
  exact largeV_centered_divergence o ha _

/-- The large profile at an arbitrary center is the genuine translate of
the centered profile. This is an equality of the original cutoff formulas. -/
theorem largeV_eq_translate (o : Bool) (a : ℝ) (c : Plane) :
    largeV o a c.1 c.2 = TranslatedInteractions.translate c (largeV o a 0 0) := by
  funext p
  simp only [largeV, TranslatedInteractions.translate, Prod.fst_sub, Prod.snd_sub, sub_zero]

/-- The centered large cutoff has the sharp sufficient product-norm
support radius 5a used in its no-cross-image estimate. -/
theorem largeV_centered_support_norm (o : Bool) {a : ℝ} (ha : 0 < a) (p : Plane)
    (hp : largeV o a 0 0 p ≠ 0) : ‖p‖ ≤ 5 * a := by
  have hq := largeV_tsupport_subset o a 0 0 (subset_tsupport (largeV o a 0 0) hp)
  change (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 ≤ 25 * a ^ 2 at hq
  simp only [sub_zero] at hq
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (by positivity),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) (by positivity)⟩

def largePrimitive (o : Bool) (a : ℝ) : ℝ → ℝ :=
  Radial.radialPotential (rho o a) (25 * a ^ 2)

theorem largePrimitive_hasDerivAt (o : Bool) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    HasDerivAt (largePrimitive o a) (-(rho o a q) ^ 2 / 2) q :=
  Radial.radialPotential_hasDerivAt (rho_contDiff o ha).continuous (25 * a ^ 2) q

theorem largePrimitive_contDiff (o : Bool) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (largePrimitive o a) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun q => (largePrimitive_hasDerivAt o ha q).differentiableAt, ?_⟩
  have he : deriv (largePrimitive o a) = fun q => -(rho o a q) ^ 2 / 2 :=
    funext (fun q => (largePrimitive_hasDerivAt o ha q).deriv)
  rw [he]
  exact ((rho_contDiff o ha).pow 2).neg.div_const 2

/-- Choosing the upper endpoint of the radial primitive at the cutoff
radius makes the potential itself vanish outside that radius. -/
theorem largePrimitive_eq_zero (o : Bool) {a q : ℝ} (hq : 25 * a ^ 2 ≤ q) :
    largePrimitive o a q = 0 := by
  have hz : (∫ t in q..25 * a ^ 2, (rho o a t) ^ 2) =
      ∫ _t in q..25 * a ^ 2, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (25 * a ^ 2) q := by simpa only [uIcc_of_ge hq] using ht
    change (rho o a t) ^ 2 = 0
    rw [rho_eq_zero o ht'.1]
    norm_num
  unfold largePrimitive Radial.radialPotential
  rw [hz, intervalIntegral.integral_zero, mul_zero]

def largePotential (o : Bool) (a : ℝ) (p : Plane) : ℝ :=
  largePrimitive o a (p.1 ^ 2 + p.2 ^ 2)

theorem largePotential_contDiff (o : Bool) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (largePotential o a) :=
  (largePrimitive_contDiff o ha).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))

theorem largePotential_eq_zero (o : Bool) {a : ℝ} {p : Plane}
    (hp : 25 * a ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : largePotential o a p = 0 :=
  largePrimitive_eq_zero o hp

theorem largePotential_support_norm (o : Bool) {a : ℝ} (ha : 0 < a) (p : Plane)
    (hp : largePotential o a p ≠ 0) : ‖p‖ ≤ 5 * a := by
  have hq : p.1 ^ 2 + p.2 ^ 2 ≤ 25 * a ^ 2 := by
    by_contra hn
    exact hp (largePotential_eq_zero o (le_of_lt (lt_of_not_ge hn)))
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (by positivity),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) (by positivity)⟩

theorem largePotential_hasCompactSupport (o : Bool) {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (largePotential o a) :=
  hasCompactSupport_of_support_bound (largePotential_support_norm o ha)

/-- The actual convection-gradient identity for the exact large cutoff.
The corresponding stationary Euler pressure is minus this potential. -/
theorem largeV_centered_selfTransport_eq_gradient (o : Bool) {a : ℝ} (ha : 0 < a) (p : Plane) :
    transport (largeV o a 0 0) (largeV o a 0 0) p =
      planarGradient (largePotential o a) p := by
  rw [transport_eq_slices ((largeV_contDiff o ha 0 0).differentiable (by simp) p)]
  unfold planarGradient
  rw [fderiv_first_eq_deriv_slice ((largePotential_contDiff o ha).differentiable (by simp) p),
    fderiv_second_eq_deriv_slice ((largePotential_contDiff o ha).differentiable (by simp) p)]
  simpa only [largeV, sub_zero, largePotential, largePrimitive, Radial.radialX,
    Radial.radialY] using Radial.radial_convection_is_gradient
      ((rho_contDiff o ha).differentiable (by simp)) (25 * a ^ 2) p.1 p.2

theorem largeStress_hasCompactSupport (o : Bool) {a : ℝ} (ha : 0 < a) (e : Entry) :
    HasCompactSupport (mixedStress (largeV o a 0 0) (largeV o a 0 0) e) := by
  have hc₁ := hasCompactSupport_of_support_bound
    (fst_support_bound (largeV_centered_support_norm o ha))
  have hc₂ := hasCompactSupport_of_support_bound
    (snd_support_bound (largeV_centered_support_norm o ha))
  cases e with
  | nn => exact hc₁.mul_right.add hc₁.mul_right
  | ne => exact hc₁.mul_right.add hc₁.mul_right
  | ee => exact hc₂.mul_right.add hc₂.mul_right

/-- Stationarity of the centered periodization follows from the proved
self-stress product identity. The support radius is 5a, hence 10a<L. -/
theorem periodicCenteredLarge_selfTransport_eq_gradient (o : Bool) {L a : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hsmall : 10 * a < L) (p : Plane) :
    transport (periodizeVector L (largeV o a 0 0))
      (periodizeVector L (largeV o a 0 0)) p =
      planarGradient (periodize L (largePotential o a)) p := by
  have hm : 2 * (5 * a) < L := by linarith
  have hV := periodizeVector_contDiff hL (largeV_contDiff o ha 0 0)
    (largeV_centered_support_norm o ha)
  have hdV := divergence_periodizeVector_zero hL (largeV_contDiff o ha 0 0)
    (largeV_centered_support_norm o ha) (largeV_centered_divergence o ha)
  have hS : (fun e => periodize L (mixedStress (largeV o a 0 0) (largeV o a 0 0) e)) =
      mixedStress (periodizeVector L (largeV o a 0 0))
        (periodizeVector L (largeV o a 0 0)) := by
    funext e
    exact periodize_mixedEntry hL hm e (largeV_centered_support_norm o ha)
      (largeV_centered_support_norm o ha)
  have hinner : stressDivergence (mixedStress (largeV o a 0 0) (largeV o a 0 0)) =
      fun q => planarGradient (largePotential o a) q + planarGradient (largePotential o a) q := by
    funext q
    rw [mixedStress_divergence_of_solenoidal
      ((largeV_contDiff o ha 0 0).differentiable (by simp) q)
      ((largeV_contDiff o ha 0 0).differentiable (by simp) q)
      (largeV_centered_divergence o ha q)
      (largeV_centered_divergence o ha q),
      largeV_centered_selfTransport_eq_gradient o ha]
  have h := mixedStress_divergence_of_solenoidal
    (hV.differentiable (by simp) p) (hV.differentiable (by simp) p) (hdV p) (hdV p)
  rw [← hS, stressDivergence_periodize hL (largeStress_hasCompactSupport o ha)
    (mixedStress_contDiff (largeV_contDiff o ha 0 0) (largeV_contDiff o ha 0 0)), hinner,
    periodize_gradient_add_self hL (largePotential_hasCompactSupport o ha)
      (largePotential_contDiff o ha)] at h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    simp only [Prod.fst_add] at h₁
    linarith
  · have h₂ := congrArg Prod.snd h
    simp only [Prod.snd_add] at h₂
    linarith

theorem periodize_largeV_eq_translate (o : Bool) (L a : ℝ) (c : Plane) :
    periodizeVector L (largeV o a c.1 c.2) =
      TranslatedInteractions.translate c (periodizeVector L (largeV o a 0 0)) := by
  rw [largeV_eq_translate, periodizeVector_translate]

def periodizedLargePotential (o : Bool) (L a : ℝ) (c : Plane) : Plane → ℝ :=
  TranslatedInteractions.translate c (periodize L (largePotential o a))

theorem periodizedLargePotential_contDiff (o : Bool) {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (c : Plane) : ContDiff ℝ (⊤ : ℕ∞) (periodizedLargePotential o L a c) :=
  translate_contDiff c
    (contDiff_periodize hL (largePotential_hasCompactSupport o ha) (largePotential_contDiff o ha))

theorem periodizedLargePotential_periodic (o : Bool) (L a : ℝ) (c p : Plane) (n : Lattice) :
    periodizedLargePotential o L a c (p + shift L n) = periodizedLargePotential o L a c p :=
  translate_periodic c (periodize_shift L (largePotential o a)) p n

/-- Every translated large cutoff has an actual periodic gradient as its
self transport. Arbitrary centers are handled by translation after the
centered no-cross-image calculation. -/
theorem periodizedLarge_selfTransport_eq_gradient (o : Bool) {L a : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hsmall : 10 * a < L) (c p : Plane) :
    transport (periodizeVector L (largeV o a c.1 c.2))
      (periodizeVector L (largeV o a c.1 c.2)) p =
      planarGradient (periodizedLargePotential o L a c) p := by
  rw [periodize_largeV_eq_translate, transport_translate]
  change TranslatedInteractions.translate c
    (transport (periodizeVector L (largeV o a 0 0)) (periodizeVector L (largeV o a 0 0))) p =
      planarGradient (TranslatedInteractions.translate c (periodize L (largePotential o a))) p
  rw [planarGradient_translate]
  exact periodicCenteredLarge_selfTransport_eq_gradient o hL ha hsmall (p - c)

/-- The actual unit-period large field at an arbitrary physical center. -/
def periodicLarge (o : Bool) (a : ℝ) (c : Plane) : Plane → Plane :=
  periodizeVector 1 (largeV o a c.1 c.2)

theorem periodicLarge_contDiff (o : Bool) {a : ℝ} (ha : 0 < a) (c : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicLarge o a c) :=
  LocalCoreTransport.periodizeVector_contDiff_of_compact zero_lt_one
    (largeV_hasCompactSupport o ha c.1 c.2) (largeV_contDiff o ha c.1 c.2)

theorem periodicLarge_periodic (o : Bool) (a : ℝ) (c p : Plane) (n : Lattice) :
    periodicLarge o a c (p + shift 1 n) = periodicLarge o a c p :=
  periodizeVector_shift 1 (largeV o a c.1 c.2) p n

theorem periodicLarge_divergence (o : Bool) {a : ℝ} (ha : 0 < a) (c p : Plane) :
    divergence (periodicLarge o a c) p = 0 := by
  unfold periodicLarge
  rw [periodize_largeV_eq_translate]
  change divergence (fun q => periodizeVector 1 (largeV o a 0 0) (q - c)) p = 0
  simp only [sub_eq_add_neg]
  rw [VortexTransport.divergence_translate]
  exact divergence_periodizeVector_zero zero_lt_one (largeV_contDiff o ha 0 0)
    (largeV_centered_support_norm o ha) (largeV_centered_divergence o ha) _

/-- Canonical smooth quotient realization of the actual unit-period field. -/
def largeSmooth (o : Bool) {a : ℝ} (ha : 0 < a) (c : Plane) : SmoothVector :=
  SobolevLens.ofPeriodicPlanar (periodicLarge o a c)
    (periodicLarge_contDiff o ha c) (periodicLarge_periodic o a c)

def largeSobolev (o : Bool) (m : ℕ) {a : ℝ} (ha : 0 < a) (c : Plane) : Sobolev (m : ℝ) :=
  ofSmoothVector m (largeSmooth o ha c)

theorem largeSmooth_hasZeroDivergence (o : Bool) {a : ℝ} (ha : 0 < a) (c : Plane) :
    TorusSolenoidal.HasZeroDivergence (largeSmooth o ha c) :=
  TorusSolenoidal.ofPeriodicPlanar_hasZeroDivergence _ _ _ (periodicLarge_divergence o ha c)

theorem projection_largeSobolev (o : Bool) (m : ℕ) {a : ℝ} (ha : 0 < a) (c : Plane) :
    projection (m : ℝ) (largeSobolev o m ha c) = largeSobolev o m ha c :=
  TorusSolenoidal.projection_ofSmoothVector_of_divergence_zero m _
    (largeSmooth_hasZeroDivergence o ha c)

/-- The actual physical self transport, independently descended to the
torus before any packet-smallness hypothesis is supplied. -/
def largeSelfTransportSmooth (o : Bool) {a : ℝ} (ha : 0 < a) (c : Plane) : SmoothVector :=
  SobolevLens.ofPeriodicPlanar (transport (periodicLarge o a c) (periodicLarge o a c))
    (selfTransport_contDiff (periodicLarge_contDiff o ha c))
    (selfTransport_periodic (periodicLarge_periodic o a c))

def largePotentialSmooth (o : Bool) {a : ℝ} (ha : 0 < a) (c : Plane) : SmoothScalar :=
  ofRealPeriodic (periodizedLargePotential o 1 a c)
    (periodizedLargePotential_contDiff o zero_lt_one ha c) (periodizedLargePotential_periodic o 1 a c)

theorem largeSelfTransportSmooth_eq_gradient (o : Bool) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    largeSelfTransportSmooth o ha c = TorusWeakDivergence.gradient (largePotentialSmooth o ha c) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  have hp := periodizedLarge_selfTransport_eq_gradient o zero_lt_one ha hsmall c p
  have hf := (periodizedLargePotential_contDiff o zero_lt_one ha c).differentiable (by simp) p
  fin_cases i
  · change ((transport (periodicLarge o a c) (periodicLarge o a c) p).1 : ℂ) =
      fderiv ℝ (fun q => (periodizedLargePotential o 1 a c q : ℂ)) p (1, 0)
    rw [show transport (periodicLarge o a c) (periodicLarge o a c) p =
      planarGradient (periodizedLargePotential o 1 a c) p from hp,
      TorusSolenoidal.fderiv_complexify hf]
    rfl
  · change ((transport (periodicLarge o a c) (periodicLarge o a c) p).2 : ℂ) =
      fderiv ℝ (fun q => (periodizedLargePotential o 1 a c q : ℂ)) p (0, 1)
    rw [show transport (periodicLarge o a c) (periodicLarge o a c) p =
      planarGradient (periodizedLargePotential o 1 a c) p from hp,
      TorusSolenoidal.fderiv_complexify hf]
    rfl

theorem leray_largeSelfTransport_eq_zero (o : Bool) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    leray (vectorL2 (largeSelfTransportSmooth o ha c)) = 0 := by
  rw [largeSelfTransportSmooth_eq_gradient o ha hsmall]
  exact TorusWeakDivergence.leray_gradient (largePotentialSmooth o ha c)

/-- Actual Euler stationarity of every large periodic cutoff, in each
integer Sobolev order. This includes all three actuator centers. -/
theorem projected_largeSelfTransport_eq_zero (o : Bool) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    projection (m : ℝ) (ofSmoothVector m (largeSelfTransportSmooth o ha c)) = 0 := by
  apply Subtype.ext
  exact leray_largeSelfTransport_eq_zero o ha hsmall c

open LocalCoreTransport CoreTransportSobolev PhysicalQuadratic

theorem selfConvection_periodicLarge_eq_zero (o : Bool) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    selfConvection m (periodicLarge o a c) (periodicLarge_contDiff o ha c)
      (periodicLarge_periodic o a c) = 0 :=
  projected_largeSelfTransport_eq_zero o m ha hsmall c

open SobolevLens FourierLeray

theorem periodicLarge_mean_zero (o : Bool) (m : ℕ) {a : ℝ} (ha : 0 < a) (c : Plane) :
    mean (planarSobolev m (periodicLarge o a c) (periodicLarge_contDiff o ha c)
      (periodicLarge_periodic o a c)).1 = 0 :=
  ActuatorMean.planarSobolev_mean_zero_of_compact_solenoidal_periodize m _ (largeV o a c.1 c.2)
    (periodicLarge_contDiff o ha c) (periodicLarge_periodic o a c)
    (largeV_contDiff o ha c.1 c.2) (largeV_hasCompactSupport o ha c.1 c.2)
    (largeV_divergence o ha c) rfl

end ControlFoundations.PeriodicCutoffs
