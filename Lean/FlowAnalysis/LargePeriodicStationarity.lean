module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicStationarity
public import FlowAnalysis.PeriodicCoreField

@[expose] public section

/-!
# Actual periodic Euler stationarity of the large cutoff vortices

The large radial coefficient is the exact smooth cutoff `rho`.
Its compact spatial potential is formed by integrating `rho^2` up to
`25*a^2`. The actual planar self transport equals its gradient. With the
explicit no-cross-image margin `10*a < L`, periodization preserves the
self-stress identity and hence periodic self transport is a periodic
gradient. Translation permits arbitrary centers. The actual full-mean
Leray projector annihilates this self transport in L² and every integer H^m.
Neither periodic stationarity nor a pressure identity is supplied as a premise.
-/

noncomputable section

namespace FlowAnalysis.LargePeriodicStationarity

open Set MeasureTheory Cutoff PhysicalStress Periodization PeriodicVortices VortexTransport
open TranslatedInteractions PeriodicStationarity TorusSmooth TorusFourier SmoothSobolev TorusSobolev

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

/-- The large profile at an arbitrary center is the genuine translate of
the centered profile. This is an equality of the original cutoff formulas. -/
theorem largeV_eq_translate (a : ℝ) (c : Plane) :
    largeV a c.1 c.2 = TranslatedInteractions.translate c (largeV a 0 0) := by
  funext p
  simp only [largeV, TranslatedInteractions.translate, Prod.fst_sub, Prod.snd_sub, sub_zero]

/-- The centered large cutoff has the sharp sufficient product-norm
support radius 5a used in its no-cross-image estimate. -/
theorem largeV_centered_support_norm {a : ℝ} (ha : 0 < a) (p : Plane)
    (hp : largeV a 0 0 p ≠ 0) : ‖p‖ ≤ 5 * a := by
  have hq := largeV_tsupport_subset a 0 0 (subset_tsupport (largeV a 0 0) hp)
  change (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 ≤ 25 * a ^ 2 at hq
  simp only [sub_zero] at hq
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (by positivity),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) (by positivity)⟩

def largePrimitive (a : ℝ) : ℝ → ℝ :=
  Radial.radialPotential (rho a) (25 * a ^ 2)

theorem largePrimitive_hasDerivAt {a : ℝ} (ha : 0 < a) (q : ℝ) :
    HasDerivAt (largePrimitive a) (-(rho a q) ^ 2 / 2) q :=
  Radial.radialPotential_hasDerivAt (rho_contDiff ha).continuous (25 * a ^ 2) q

theorem largePrimitive_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (largePrimitive a) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun q => (largePrimitive_hasDerivAt ha q).differentiableAt, ?_⟩
  have he : deriv (largePrimitive a) = fun q => -(rho a q) ^ 2 / 2 :=
    funext (fun q => (largePrimitive_hasDerivAt ha q).deriv)
  rw [he]
  exact ((rho_contDiff ha).pow 2).neg.div_const 2

/-- Choosing the upper endpoint of the radial primitive at the cutoff
radius makes the potential itself vanish outside that radius. -/
theorem largePrimitive_eq_zero {a q : ℝ} (hq : 25 * a ^ 2 ≤ q) :
    largePrimitive a q = 0 := by
  have hz : (∫ t in q..25 * a ^ 2, (rho a t) ^ 2) =
      ∫ _t in q..25 * a ^ 2, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (25 * a ^ 2) q := by simpa only [uIcc_of_ge hq] using ht
    change (rho a t) ^ 2 = 0
    rw [rho_eq_zero ht'.1]
    norm_num
  unfold largePrimitive Radial.radialPotential
  rw [hz, intervalIntegral.integral_zero, mul_zero]

def largePotential (a : ℝ) (p : Plane) : ℝ :=
  largePrimitive a (p.1 ^ 2 + p.2 ^ 2)

theorem largePotential_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (largePotential a) :=
  (largePrimitive_contDiff ha).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))

theorem largePotential_eq_zero {a : ℝ} {p : Plane}
    (hp : 25 * a ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : largePotential a p = 0 :=
  largePrimitive_eq_zero hp

theorem largePotential_support_norm {a : ℝ} (ha : 0 < a) (p : Plane)
    (hp : largePotential a p ≠ 0) : ‖p‖ ≤ 5 * a := by
  have hq : p.1 ^ 2 + p.2 ^ 2 ≤ 25 * a ^ 2 := by
    by_contra hn
    exact hp (largePotential_eq_zero (le_of_lt (lt_of_not_ge hn)))
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (by positivity),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) (by positivity)⟩

theorem largePotential_hasCompactSupport {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (largePotential a) :=
  hasCompactSupport_of_support_bound (largePotential_support_norm ha)

/-- The actual convection-gradient identity for the exact large cutoff.
The corresponding stationary Euler pressure is minus this potential. -/
theorem largeV_centered_selfTransport_eq_gradient {a : ℝ} (ha : 0 < a) (p : Plane) :
    transport (largeV a 0 0) (largeV a 0 0) p =
      planarGradient (largePotential a) p := by
  rw [transport_eq_slices ((largeV_contDiff ha 0 0).differentiable (by simp) p)]
  unfold planarGradient
  rw [fderiv_first_eq_deriv_slice ((largePotential_contDiff ha).differentiable (by simp) p),
    fderiv_second_eq_deriv_slice ((largePotential_contDiff ha).differentiable (by simp) p)]
  simpa only [largeV, sub_zero, largePotential, largePrimitive, Radial.radialX,
    Radial.radialY] using Radial.radial_convection_is_gradient
      ((rho_contDiff ha).differentiable (by simp)) (25 * a ^ 2) p.1 p.2

theorem largeStress_hasCompactSupport {a : ℝ} (ha : 0 < a) (e : Entry) :
    HasCompactSupport (mixedStress (largeV a 0 0) (largeV a 0 0) e) := by
  have hc₁ := hasCompactSupport_of_support_bound
    (fst_support_bound (largeV_centered_support_norm ha))
  have hc₂ := hasCompactSupport_of_support_bound
    (snd_support_bound (largeV_centered_support_norm ha))
  cases e with
  | nn => exact hc₁.mul_right.add hc₁.mul_right
  | ne => exact hc₁.mul_right.add hc₁.mul_right
  | ee => exact hc₂.mul_right.add hc₂.mul_right

/-- Stationarity of the centered periodization follows from the proved
self-stress product identity. The support radius is 5a, hence 10a<L. -/
theorem periodicCenteredLarge_selfTransport_eq_gradient {L a : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hsmall : 10 * a < L) (p : Plane) :
    transport (periodizeVector L (largeV a 0 0))
      (periodizeVector L (largeV a 0 0)) p =
      planarGradient (periodize L (largePotential a)) p := by
  have hm : 2 * (5 * a) < L := by linarith
  have hV := periodizeVector_contDiff hL (largeV_contDiff ha 0 0)
    (largeV_centered_support_norm ha)
  have hdV := divergence_periodizeVector_zero hL (largeV_contDiff ha 0 0)
    (largeV_centered_support_norm ha) (PeriodicCoreField.largeV_centered_divergence ha)
  have hS : (fun e => periodize L (mixedStress (largeV a 0 0) (largeV a 0 0) e)) =
      mixedStress (periodizeVector L (largeV a 0 0))
        (periodizeVector L (largeV a 0 0)) := by
    funext e
    exact periodize_mixedEntry hL hm e (largeV_centered_support_norm ha)
      (largeV_centered_support_norm ha)
  have hinner : stressDivergence (mixedStress (largeV a 0 0) (largeV a 0 0)) =
      fun q => planarGradient (largePotential a) q + planarGradient (largePotential a) q := by
    funext q
    rw [mixedStress_divergence_of_solenoidal
      ((largeV_contDiff ha 0 0).differentiable (by simp) q)
      ((largeV_contDiff ha 0 0).differentiable (by simp) q)
      (PeriodicCoreField.largeV_centered_divergence ha q)
      (PeriodicCoreField.largeV_centered_divergence ha q),
      largeV_centered_selfTransport_eq_gradient ha]
  have h := mixedStress_divergence_of_solenoidal
    (hV.differentiable (by simp) p) (hV.differentiable (by simp) p) (hdV p) (hdV p)
  rw [← hS, stressDivergence_periodize hL (largeStress_hasCompactSupport ha)
    (mixedStress_contDiff (largeV_contDiff ha 0 0) (largeV_contDiff ha 0 0)), hinner,
    periodize_gradient_add_self hL (largePotential_hasCompactSupport ha)
      (largePotential_contDiff ha)] at h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    simp only [Prod.fst_add] at h₁
    linarith
  · have h₂ := congrArg Prod.snd h
    simp only [Prod.snd_add] at h₂
    linarith

theorem periodize_largeV_eq_translate (L a : ℝ) (c : Plane) :
    periodizeVector L (largeV a c.1 c.2) =
      TranslatedInteractions.translate c (periodizeVector L (largeV a 0 0)) := by
  rw [largeV_eq_translate, periodizeVector_translate]

def periodizedLargePotential (L a : ℝ) (c : Plane) : Plane → ℝ :=
  TranslatedInteractions.translate c (periodize L (largePotential a))

theorem periodizedLargePotential_contDiff {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (c : Plane) : ContDiff ℝ (⊤ : ℕ∞) (periodizedLargePotential L a c) :=
  translate_contDiff c
    (contDiff_periodize hL (largePotential_hasCompactSupport ha) (largePotential_contDiff ha))

theorem periodizedLargePotential_periodic (L a : ℝ) (c p : Plane) (n : Lattice) :
    periodizedLargePotential L a c (p + shift L n) = periodizedLargePotential L a c p :=
  translate_periodic c (periodize_shift L (largePotential a)) p n

/-- Every translated large cutoff has an actual periodic gradient as its
self transport. Arbitrary centers are handled by translation after the
centered no-cross-image calculation. -/
theorem periodizedLarge_selfTransport_eq_gradient {L a : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hsmall : 10 * a < L) (c p : Plane) :
    transport (periodizeVector L (largeV a c.1 c.2))
      (periodizeVector L (largeV a c.1 c.2)) p =
      planarGradient (periodizedLargePotential L a c) p := by
  rw [periodize_largeV_eq_translate, transport_translate]
  change TranslatedInteractions.translate c
    (transport (periodizeVector L (largeV a 0 0)) (periodizeVector L (largeV a 0 0))) p =
      planarGradient (TranslatedInteractions.translate c (periodize L (largePotential a))) p
  rw [planarGradient_translate]
  exact periodicCenteredLarge_selfTransport_eq_gradient hL ha hsmall (p - c)

/-- The actual unit-period large field at an arbitrary physical center. -/
def periodicLarge (a : ℝ) (c : Plane) : Plane → Plane :=
  periodizeVector 1 (largeV a c.1 c.2)

theorem periodicLarge_contDiff {a : ℝ} (ha : 0 < a) (c : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicLarge a c) :=
  LocalCoreTransport.periodizeVector_contDiff_of_compact zero_lt_one
    (largeV_hasCompactSupport ha c.1 c.2) (largeV_contDiff ha c.1 c.2)

theorem periodicLarge_periodic (a : ℝ) (c p : Plane) (n : Lattice) :
    periodicLarge a c (p + shift 1 n) = periodicLarge a c p :=
  periodizeVector_shift 1 (largeV a c.1 c.2) p n

theorem periodicLarge_divergence {a : ℝ} (ha : 0 < a) (c p : Plane) :
    divergence (periodicLarge a c) p = 0 := by
  unfold periodicLarge
  rw [periodize_largeV_eq_translate]
  change divergence (fun q => periodizeVector 1 (largeV a 0 0) (q - c)) p = 0
  simp only [sub_eq_add_neg]
  rw [VortexTransport.divergence_translate]
  exact divergence_periodizeVector_zero zero_lt_one (largeV_contDiff ha 0 0)
    (largeV_centered_support_norm ha) (PeriodicCoreField.largeV_centered_divergence ha) _

/-- Canonical smooth quotient realization of the actual unit-period field. -/
def largeSmooth {a : ℝ} (ha : 0 < a) (c : Plane) : SmoothVector :=
  SobolevLens.ofPeriodicPlanar (periodicLarge a c)
    (periodicLarge_contDiff ha c) (periodicLarge_periodic a c)

def largeSobolev (m : ℕ) {a : ℝ} (ha : 0 < a) (c : Plane) : Sobolev (m : ℝ) :=
  ofSmoothVector m (largeSmooth ha c)

theorem largeSmooth_hasZeroDivergence {a : ℝ} (ha : 0 < a) (c : Plane) :
    TorusSolenoidal.HasZeroDivergence (largeSmooth ha c) :=
  TorusSolenoidal.ofPeriodicPlanar_hasZeroDivergence _ _ _ (periodicLarge_divergence ha c)

theorem projection_largeSobolev (m : ℕ) {a : ℝ} (ha : 0 < a) (c : Plane) :
    projection (m : ℝ) (largeSobolev m ha c) = largeSobolev m ha c :=
  TorusSolenoidal.projection_ofSmoothVector_of_divergence_zero m _
    (largeSmooth_hasZeroDivergence ha c)

/-- The actual physical self transport, independently descended to the
torus before any packet-smallness hypothesis is supplied. -/
def largeSelfTransportSmooth {a : ℝ} (ha : 0 < a) (c : Plane) : SmoothVector :=
  SobolevLens.ofPeriodicPlanar (transport (periodicLarge a c) (periodicLarge a c))
    (selfTransport_contDiff (periodicLarge_contDiff ha c))
    (selfTransport_periodic (periodicLarge_periodic a c))

def largePotentialSmooth {a : ℝ} (ha : 0 < a) (c : Plane) : SmoothScalar :=
  ofRealPeriodic (periodizedLargePotential 1 a c)
    (periodizedLargePotential_contDiff zero_lt_one ha c) (periodizedLargePotential_periodic 1 a c)

theorem largeSelfTransportSmooth_eq_gradient {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    largeSelfTransportSmooth ha c = TorusWeakDivergence.gradient (largePotentialSmooth ha c) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  have hp := periodizedLarge_selfTransport_eq_gradient zero_lt_one ha hsmall c p
  have hf := (periodizedLargePotential_contDiff zero_lt_one ha c).differentiable (by simp) p
  fin_cases i
  · change ((transport (periodicLarge a c) (periodicLarge a c) p).1 : ℂ) =
      fderiv ℝ (fun q => (periodizedLargePotential 1 a c q : ℂ)) p (1, 0)
    rw [show transport (periodicLarge a c) (periodicLarge a c) p =
      planarGradient (periodizedLargePotential 1 a c) p from hp,
      TorusSolenoidal.fderiv_complexify hf]
    rfl
  · change ((transport (periodicLarge a c) (periodicLarge a c) p).2 : ℂ) =
      fderiv ℝ (fun q => (periodizedLargePotential 1 a c q : ℂ)) p (0, 1)
    rw [show transport (periodicLarge a c) (periodicLarge a c) p =
      planarGradient (periodizedLargePotential 1 a c) p from hp,
      TorusSolenoidal.fderiv_complexify hf]
    rfl

theorem leray_largeSelfTransport_eq_zero {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    leray (vectorL2 (largeSelfTransportSmooth ha c)) = 0 := by
  rw [largeSelfTransportSmooth_eq_gradient ha hsmall]
  exact TorusWeakDivergence.leray_gradient (largePotentialSmooth ha c)

/-- Actual Euler stationarity of every large periodic cutoff, in each
integer Sobolev order. This includes all three actuator centers. -/
theorem projected_largeSelfTransport_eq_zero (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hsmall : 10 * a < 1) (c : Plane) :
    projection (m : ℝ) (ofSmoothVector m (largeSelfTransportSmooth ha c)) = 0 := by
  apply Subtype.ext
  exact leray_largeSelfTransport_eq_zero ha hsmall c

end FlowAnalysis.LargePeriodicStationarity
