module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusSolenoidal
public import FlowAnalysis.TranslatedInteractions
public import FlowAnalysis.Radial

@[expose] public section

/-!
# Actual Euler stationarity of centered periodic seed vortices

An actual smooth compact radial potential has gradient equal to the seed's
self transport. With the explicit no-cross-image margin, periodization of
the mixed stress identifies periodic self transport with the gradient of
the periodized potential. Translation preserves the identity. The genuine
torus Leray projection then annihilates this actual gradient, in L² and H^m.
Stationarity is a conclusion, not a hypothesis supplied for the seed.
-/

noncomputable section

namespace FlowAnalysis.PeriodicStationarity

open Set MeasureTheory PhysicalStress Periodization PeriodicVortices VortexTransport
open TranslatedInteractions TorusSmooth TorusFourier SmoothSobolev TorusSobolev

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

def seedPrimitive (R : ℝ) : ℝ → ℝ :=
  Radial.radialPotential (Cutoff.seedCoefficient R) (R ^ 2)

theorem seedPrimitive_hasDerivAt (R q : ℝ) :
    HasDerivAt (seedPrimitive R) (-(Cutoff.seedCoefficient R q) ^ 2 / 2) q :=
  Radial.radialPotential_hasDerivAt (Cutoff.seedCoefficient_contDiff R).continuous (R ^ 2) q

theorem seedPrimitive_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (seedPrimitive R) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun q => (seedPrimitive_hasDerivAt R q).differentiableAt, ?_⟩
  have he : deriv (seedPrimitive R) = fun q => -(Cutoff.seedCoefficient R q) ^ 2 / 2 :=
    funext (fun q => (seedPrimitive_hasDerivAt R q).deriv)
  rw [he]
  exact ((Cutoff.seedCoefficient_contDiff R).pow 2).neg.div_const 2

/-- The integration constant is chosen so that the potential itself, not
only its derivative, vanishes outside the seed radius. -/
theorem seedPrimitive_eq_zero {R q : ℝ} (hq : R ^ 2 ≤ q) : seedPrimitive R q = 0 := by
  have hz : (∫ t in q..R ^ 2, (Cutoff.seedCoefficient R t) ^ 2) =
      ∫ _t in q..R ^ 2, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (R ^ 2) q := by simpa only [uIcc_of_ge hq] using ht
    change (Cutoff.seedCoefficient R t) ^ 2 = 0
    rw [Cutoff.seedCoefficient_zero ht'.1]
    norm_num
  unfold seedPrimitive Radial.radialPotential
  rw [hz, intervalIntegral.integral_zero, mul_zero]

def seedPotential (R : ℝ) (p : Plane) : ℝ := seedPrimitive R (p.1 ^ 2 + p.2 ^ 2)

theorem seedPotential_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (seedPotential R) :=
  (seedPrimitive_contDiff R).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))

theorem seedPotential_eq_zero {R : ℝ} {p : Plane}
    (hp : R ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : seedPotential R p = 0 :=
  seedPrimitive_eq_zero hp

theorem seedPotential_support_norm {R : ℝ} (hR : 0 < R) (p : Plane)
    (hp : seedPotential R p ≠ 0) : ‖p‖ ≤ R := by
  have hq : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by
    by_contra hn
    exact hp (seedPotential_eq_zero (le_of_lt (lt_of_not_ge hn)))
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hR.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hR.le⟩

theorem seedPotential_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (seedPotential R) :=
  hasCompactSupport_of_support_bound (seedPotential_support_norm hR)

def planarGradient (f : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1))

theorem planarGradient_contDiff {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (planarGradient f) :=
  (directional_contDiff hf (1, 0)).prodMk (directional_contDiff hf (0, 1))

theorem planarGradient_periodic {f : Plane → ℝ} {L : ℝ}
    (hp : ∀ p n, f (p + shift L n) = f p) (p : Plane) (n : Lattice) :
    planarGradient f (p + shift L n) = planarGradient f p :=
  Prod.ext (directional_shift hp (1, 0) p n) (directional_shift hp (0, 1) p n)

theorem transport_eq_slices {u v : Plane → Plane} {p : Plane}
    (hv : DifferentiableAt ℝ v p) : transport u v p =
      ((u p).1 * deriv (fun t => (v (t, p.2)).1) p.1 +
        (u p).2 * deriv (fun t => (v (p.1, t)).1) p.2,
       (u p).1 * deriv (fun t => (v (t, p.2)).2) p.1 +
        (u p).2 * deriv (fun t => (v (p.1, t)).2) p.2) := by
  apply Prod.ext
  · rw [transport_first hv]
    simp only [directional, fderiv_first_eq_deriv_slice hv.fst,
      fderiv_second_eq_deriv_slice hv.fst]
  · rw [transport_second hv]
    simp only [directional, fderiv_first_eq_deriv_slice hv.snd,
      fderiv_second_eq_deriv_slice hv.snd]

/-- Actual self transport of the compact physical seed is the gradient of
the explicitly integrated, smooth compact potential. -/
theorem seed_selfTransport_eq_gradient (R : ℝ) (p : Plane) :
    transport (Cutoff.smallW R) (Cutoff.smallW R) p = planarGradient (seedPotential R) p := by
  rw [transport_eq_slices ((Cutoff.smallW_contDiff R).differentiable (by simp) p)]
  unfold planarGradient
  rw [fderiv_first_eq_deriv_slice ((seedPotential_contDiff R).differentiable (by simp) p),
    fderiv_second_eq_deriv_slice ((seedPotential_contDiff R).differentiable (by simp) p)]
  exact Radial.radial_convection_is_gradient
    ((Cutoff.seedCoefficient_contDiff R).differentiable (by simp)) (R ^ 2) p.1 p.2

theorem seedStress_hasCompactSupport {R : ℝ} (hR : 0 < R) (e : Entry) :
    HasCompactSupport (mixedStress (Cutoff.smallW R) (Cutoff.smallW R) e) := by
  have hc₁ := hasCompactSupport_of_support_bound (fst_support_bound (smallW_support_norm hR))
  have hc₂ := hasCompactSupport_of_support_bound (snd_support_bound (smallW_support_norm hR))
  cases e with
  | nn => exact hc₁.mul_right.add hc₁.mul_right
  | ne => exact hc₁.mul_right.add hc₁.mul_right
  | ee => exact hc₂.mul_right.add hc₂.mul_right

/-- The actual row divergence commutes with compact smooth tensor
periodization. -/
theorem stressDivergence_periodize {L : ℝ} (hL : 0 < L) {S : Entry → Plane → ℝ}
    (hc : ∀ e, HasCompactSupport (S e)) (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e))
    (p : Plane) :
    stressDivergence (fun e => periodize L (S e)) p =
      periodizeVector L (stressDivergence S) p := by
  apply Prod.ext
  · change fderiv ℝ (periodize L (S .nn)) p (1, 0) +
      fderiv ℝ (periodize L (S .ne)) p (0, 1) = _
    rw [fderiv_periodize_apply hL (hc .nn) (hS .nn),
      fderiv_periodize_apply hL (hc .ne) (hS .ne)]
    exact (congrFun (periodize_add hL ((hc .nn).fderiv_apply ℝ (1, 0))
      ((hc .ne).fderiv_apply ℝ (0, 1))) p).symm
  · change fderiv ℝ (periodize L (S .ne)) p (1, 0) +
      fderiv ℝ (periodize L (S .ee)) p (0, 1) = _
    rw [fderiv_periodize_apply hL (hc .ne) (hS .ne),
      fderiv_periodize_apply hL (hc .ee) (hS .ee)]
    exact (congrFun (periodize_add hL ((hc .ne).fderiv_apply ℝ (1, 0))
      ((hc .ee).fderiv_apply ℝ (0, 1))) p).symm

theorem periodize_gradient_add_self {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Plane) :
    periodizeVector L (fun q => planarGradient f q + planarGradient f q) p =
      planarGradient (periodize L f) p + planarGradient (periodize L f) p := by
  apply Prod.ext
  · change periodize L (fun q => fderiv ℝ f q (1, 0) + fderiv ℝ f q (1, 0)) p = _
    rw [periodize_add hL (hc.fderiv_apply ℝ (1, 0)) (hc.fderiv_apply ℝ (1, 0))]
    change periodize L (fun q => fderiv ℝ f q (1, 0)) p +
      periodize L (fun q => fderiv ℝ f q (1, 0)) p = _
    rw [← fderiv_periodize_apply hL hc hf]
    rfl
  · change periodize L (fun q => fderiv ℝ f q (0, 1) + fderiv ℝ f q (0, 1)) p = _
    rw [periodize_add hL (hc.fderiv_apply ℝ (0, 1)) (hc.fderiv_apply ℝ (0, 1))]
    change periodize L (fun q => fderiv ℝ f q (0, 1)) p +
      periodize L (fun q => fderiv ℝ f q (0, 1)) p = _
    rw [← fderiv_periodize_apply hL hc hf]
    rfl

/-- No cross-image terms occur under the explicit seed packet margin.
The gradient is a globally periodic scalar potential. -/
theorem periodicSeed_selfTransport_eq_gradient {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hsmall : 2 * R < L) (p : Plane) :
    transport (periodizeVector L (Cutoff.smallW R))
      (periodizeVector L (Cutoff.smallW R)) p =
      planarGradient (periodize L (seedPotential R)) p := by
  have hV := periodizeVector_contDiff hL (Cutoff.smallW_contDiff R) (smallW_support_norm hR)
  have hdV := divergence_periodizeVector_zero hL (Cutoff.smallW_contDiff R)
    (smallW_support_norm hR) (smallW_divergence R)
  have hS : (fun e => periodize L (mixedStress (Cutoff.smallW R) (Cutoff.smallW R) e)) =
      mixedStress (periodizeVector L (Cutoff.smallW R))
        (periodizeVector L (Cutoff.smallW R)) := by
    funext e
    exact periodize_mixedEntry hL hsmall e (smallW_support_norm hR) (smallW_support_norm hR)
  have hinner : stressDivergence (mixedStress (Cutoff.smallW R) (Cutoff.smallW R)) =
      fun q => planarGradient (seedPotential R) q + planarGradient (seedPotential R) q := by
    funext q
    rw [mixedStress_divergence_of_solenoidal
      ((Cutoff.smallW_contDiff R).differentiable (by simp) q)
      ((Cutoff.smallW_contDiff R).differentiable (by simp) q)
      (smallW_divergence R q) (smallW_divergence R q), seed_selfTransport_eq_gradient]
  have h := mixedStress_divergence_of_solenoidal
    (hV.differentiable (by simp) p) (hV.differentiable (by simp) p) (hdV p) (hdV p)
  rw [← hS, stressDivergence_periodize hL (seedStress_hasCompactSupport hR)
    (mixedStress_contDiff (Cutoff.smallW_contDiff R) (Cutoff.smallW_contDiff R)), hinner,
    periodize_gradient_add_self hL (seedPotential_hasCompactSupport hR) (seedPotential_contDiff R)] at h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    simp only [Prod.fst_add] at h₁
    linarith
  · have h₂ := congrArg Prod.snd h
    simp only [Prod.snd_add] at h₂
    linarith

/-- Translate the genuine scalar potential by the same center as the seed. -/
def centeredPotential (L R : ℝ) (c : Plane) : Plane → ℝ :=
  TranslatedInteractions.translate c (periodize L (seedPotential R))

theorem centeredPotential_contDiff {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (c : Plane) : ContDiff ℝ (⊤ : ℕ∞) (centeredPotential L R c) :=
  translate_contDiff c
    (contDiff_periodize hL (seedPotential_hasCompactSupport hR) (seedPotential_contDiff R))

theorem centeredPotential_periodic (L R : ℝ) (c p : Plane) (n : Lattice) :
    centeredPotential L R c (p + shift L n) = centeredPotential L R c p :=
  translate_periodic c (periodize_shift L (seedPotential R)) p n

theorem planarGradient_translate (c : Plane) (f : Plane → ℝ) (p : Plane) :
    planarGradient (TranslatedInteractions.translate c f) p =
      TranslatedInteractions.translate c (planarGradient f) p := by
  unfold planarGradient
  rw [fderiv_translate]
  rfl

/-- Actual physical stationarity up to pressure, for every center and
every period satisfying the explicit no-cross-image margin. -/
theorem centeredSelfTransport_eq_gradient {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hsmall : 2 * R < L) (c p : Plane) :
    transport (centeredVortex L R c) (centeredVortex L R c) p =
      planarGradient (centeredPotential L R c) p := by
  rw [centeredVortex_eq_translate, transport_translate]
  change TranslatedInteractions.translate c (transport (periodizeVector L (Cutoff.smallW R))
    (periodizeVector L (Cutoff.smallW R))) p =
    planarGradient (TranslatedInteractions.translate c (periodize L (seedPotential R))) p
  rw [planarGradient_translate]
  exact periodicSeed_selfTransport_eq_gradient hL hR hsmall (p - c)

theorem selfTransport_contDiff {u : Plane → Plane}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (transport u u) :=
  (hu.fderiv_right (by simp)).clm_apply hu

theorem selfTransport_periodic {u : Plane → Plane} {L : ℝ}
    (hp : ∀ p n, u (p + shift L n) = u p) (p : Plane) (n : Lattice) :
    transport u u (p + shift L n) = transport u u p := by
  have hd : fderiv ℝ u (p + shift L n) = fderiv ℝ u p := by
    rw [← fderiv_comp_add_right]
    congr 1
    exact funext (fun q => hp q n)
  change fderiv ℝ u (p + shift L n) (u (p + shift L n)) = fderiv ℝ u p (u p)
  rw [hd, hp]

/-- The actual self transport, descended to the unit quotient torus.
This definition requires no small-radius assumption. -/
def centeredSelfTransportSmooth {R : ℝ} (hR : 0 < R) (c : Plane) : SmoothVector :=
  SobolevLens.ofPeriodicPlanar (transport (centeredVortex 1 R c) (centeredVortex 1 R c))
    (selfTransport_contDiff (centeredVortex_contDiff zero_lt_one hR c))
    (selfTransport_periodic (centeredVortex_shift 1 R c))

def centeredPotentialSmooth {R : ℝ} (hR : 0 < R) (c : Plane) : SmoothScalar :=
  ofRealPeriodic (centeredPotential 1 R c)
    (centeredPotential_contDiff zero_lt_one hR c) (centeredPotential_periodic 1 R c)

/-- The identity holds in the genuine smooth quotient field type, with
gradient defined by actual planar Fréchet differentiation. -/
theorem centeredSelfTransportSmooth_eq_gradient {R : ℝ} (hR : 0 < R)
    (hsmall : 2 * R < 1) (c : Plane) :
    centeredSelfTransportSmooth hR c =
      TorusWeakDivergence.gradient (centeredPotentialSmooth hR c) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  have hp := centeredSelfTransport_eq_gradient zero_lt_one hR hsmall c p
  have hf := (centeredPotential_contDiff zero_lt_one hR c).differentiable (by simp) p
  fin_cases i
  · change ((transport (centeredVortex 1 R c) (centeredVortex 1 R c) p).1 : ℂ) =
      fderiv ℝ (fun q => (centeredPotential 1 R c q : ℂ)) p (1, 0)
    rw [hp, TorusSolenoidal.fderiv_complexify hf]
    rfl
  · change ((transport (centeredVortex 1 R c) (centeredVortex 1 R c) p).2 : ℂ) =
      fderiv ℝ (fun q => (centeredPotential 1 R c q : ℂ)) p (0, 1)
    rw [hp, TorusSolenoidal.fderiv_complexify hf]
    rfl

/-- Actual L² Euler stationarity of each centered periodic seed vortex. -/
theorem leray_centeredSelfTransport_eq_zero {R : ℝ} (hR : 0 < R)
    (hsmall : 2 * R < 1) (c : Plane) :
    leray (vectorL2 (centeredSelfTransportSmooth hR c)) = 0 := by
  rw [centeredSelfTransportSmooth_eq_gradient hR hsmall]
  exact TorusWeakDivergence.leray_gradient (centeredPotentialSmooth hR c)

/-- The same actual projected interaction vanishes in every nonnegative
integer Sobolev space, not merely in a formal symbol space. -/
theorem projected_centeredSelfTransport_eq_zero (m : ℕ) {R : ℝ} (hR : 0 < R)
    (hsmall : 2 * R < 1) (c : Plane) :
    projection (m : ℝ) (ofSmoothVector m (centeredSelfTransportSmooth hR c)) = 0 := by
  apply Subtype.ext
  exact leray_centeredSelfTransport_eq_zero hR hsmall c

end FlowAnalysis.PeriodicStationarity
