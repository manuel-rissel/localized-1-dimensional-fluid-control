module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LinearizedVorticity

/-!
# The full linearized interaction in a rigid rotation core

For a radial vortex centered at z, the interaction with J(x-c) is the
directional derivative in J(z-c), up to a gradient. Both terms of the Euler
linearization are retained. The gradient is twice the rotated radial
velocity. Locality extends the identity to a smooth background that agrees
with J(x-c) on a neighborhood of the entire vortex support.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RigidCore

open Set Filter MeasureTheory FlowAnalysis
open PhysicalStress PeriodicStationarity GlobalVectorCalculus CoreTransportSobolev
open TranslatedInteractions LocalCoreTransport VortexTransport
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The fixed quarter turn as a genuine continuous linear map. -/
def J : Plane →L[ℝ] Plane :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem J_apply (p : Plane) : J p = (-p.2, p.1) := rfl

def rotationField (c : Plane) (p : Plane) : Plane := J (p - c)

theorem rotationField_fderiv (c p : Plane) :
    fderiv ℝ (rotationField c) p = J := by
  unfold rotationField
  simp_rw [sub_eq_add_neg]
  rw [fderiv_comp_add_right, ContinuousLinearMap.fderiv]

def radialField (b : ℝ → ℝ) (p : Plane) : Plane :=
  (Radial.radialX b p.1 p.2, Radial.radialY b p.1 p.2)

theorem radialField_contDiff {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (radialField b) := by
  have h := hb.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  exact (h.neg.mul contDiff_snd).prodMk (h.mul contDiff_fst)

/-- Differentiation in the angular direction rotates the value of a
radial vector field by the same quarter turn. -/
theorem radial_rotation_derivative {b : ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (p : Plane) :
    fderiv ℝ (radialField b) p (J p) = J (radialField b p) := by
  have hd := (radialField_contDiff hb).differentiable (by simp) p
  have hbd := hb.differentiable (by simp) (p.1 ^ 2 + p.2 ^ 2)
  apply Prod.ext
  · rw [← fderiv_first_apply hd, clm_apply_coordinates]
    simp only [J_apply, smul_eq_mul]
    rw [fderiv_first_eq_deriv_slice hd.fst, fderiv_second_eq_deriv_slice hd.fst]
    change -p.2 * deriv (fun t => Radial.radialX b t p.2) p.1 +
      p.1 * deriv (fun t => Radial.radialX b p.1 t) p.2 = -Radial.radialY b p.1 p.2
    rw [(Radial.radialX_hasDerivAt_x hbd).deriv, (Radial.radialX_hasDerivAt_y hbd).deriv]
    unfold Radial.radialY
    ring
  · rw [← fderiv_second_apply hd, clm_apply_coordinates]
    simp only [J_apply, smul_eq_mul]
    rw [fderiv_first_eq_deriv_slice hd.snd, fderiv_second_eq_deriv_slice hd.snd]
    change -p.2 * deriv (fun t => Radial.radialY b t p.2) p.1 +
      p.1 * deriv (fun t => Radial.radialY b p.1 t) p.2 = Radial.radialX b p.1 p.2
    rw [(Radial.radialY_hasDerivAt_x hbd).deriv, (Radial.radialY_hasDerivAt_y hbd).deriv]
    unfold Radial.radialX
    ring

/-- Equality of the background on a neighborhood of the support is enough
for equality of the full mixed interaction, including derivative terms. -/
theorem physicalMixed_eq_of_germ {U V w : Plane → Plane}
    (h : ∀ p ∈ tsupport w, U =ᶠ[𝓝 p] V) (p : Plane) :
    physicalMixed U w p = physicalMixed V w p := by
  by_cases hp : p ∈ tsupport w
  · unfold physicalMixed transport
    rw [(h p hp).eq_of_nhds, (h p hp).fderiv_eq]
  · unfold physicalMixed transport
    rw [image_eq_zero_of_notMem_tsupport hp, fderiv_of_notMem_tsupport ℝ hp]
    simp

/-- Exact mixed convection with rigid rotation. The second term is the
gradient correction that disappears under the Leray projection. -/
theorem rigid_mixed {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (c z p : Plane) :
    physicalMixed (rotationField c) (translate z (radialField b)) p =
      fderiv ℝ (translate z (radialField b)) p (J (z - c)) +
        (2 : ℝ) • J (radialField b (p - z)) := by
  unfold physicalMixed transport
  rw [fderiv_translate, rotationField_fderiv]
  have he : rotationField c p = J (p - z) + J (z - c) := by
    rw [← map_add]
    unfold rotationField
    congr 1
    abel
  rw [he, map_add, radial_rotation_derivative hb]
  change J (radialField b (p - z)) +
    fderiv ℝ (radialField b) (p - z) (J (z - c)) + J (radialField b (p - z)) = _
  module

/-- The actual cutoff background has exactly the same interaction as the
rigid rotation, as long as the whole translated vortex remains in its core. -/
theorem mixed_on_rotation_core {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (U : Plane → Plane) (c z : Plane)
    (hcore : ∀ p ∈ tsupport (translate z (radialField b)), U =ᶠ[𝓝 p] rotationField c)
    (p : Plane) :
    physicalMixed U (translate z (radialField b)) p =
      fderiv ℝ (translate z (radialField b)) p (J (z - c)) +
        (2 : ℝ) • J (radialField b (p - z)) := by
  rw [physicalMixed_eq_of_germ hcore]
  exact rigid_mixed hb c z p

/-- A primitive whose value vanishes at the prescribed outer squared
radius. If the radial coefficient vanishes outside that radius, this is
the compact potential of the gradient correction. -/
def primitive (b : ℝ → ℝ) (L q : ℝ) : ℝ := ∫ t in q..L, b t

theorem primitive_hasDerivAt {b : ℝ → ℝ} (hb : Continuous b) (L q : ℝ) :
    HasDerivAt (primitive b L) (-b q) q :=
  intervalIntegral.integral_hasDerivAt_left (hb.intervalIntegrable q L)
    hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt

theorem primitive_contDiff {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (L : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (primitive b L) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun q => (primitive_hasDerivAt hb.continuous L q).differentiableAt, ?_⟩
  have h : deriv (primitive b L) = fun q => -b q :=
    funext (fun q => (primitive_hasDerivAt hb.continuous L q).deriv)
  rw [h]
  exact hb.neg

def potential (b : ℝ → ℝ) (L : ℝ) (p : Plane) : ℝ :=
  primitive b L (p.1 ^ 2 + p.2 ^ 2)

theorem primitive_zero {b : ℝ → ℝ} {L q : ℝ}
    (hz : ∀ s, L ≤ s → b s = 0) (hq : L ≤ q) : primitive b L q = 0 := by
  have he : (∫ t in q..L, b t) = ∫ _t in q..L, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc L q := by simpa only [uIcc_of_ge hq] using ht
    exact hz t ht'.1
  exact he.trans (intervalIntegral.integral_zero)

/-- The scalar potential is itself compactly supported when the radial
coefficient vanishes beyond the specified squared radius. -/
theorem potential_compact {b : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hz : ∀ s, R ^ 2 ≤ s → b s = 0) :
    HasCompactSupport (potential b (R ^ 2)) := by
  apply Periodization.hasCompactSupport_of_support_bound (B := R)
  intro p hp
  have hq : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by
    by_contra hn
    exact hp (primitive_zero hz (le_of_lt (lt_of_not_ge hn)))
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hR.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hR.le⟩

theorem potential_contDiff {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (L : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (potential b L) :=
  (primitive_contDiff hb L).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))

/-- The gradient correction is the gradient of an explicitly defined
scalar integral, rather than an assumed pressure term. -/
theorem gradient_potential {b : ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (L : ℝ) (p : Plane) :
    planarGradient (potential b L) p = (2 : ℝ) • J (radialField b p) := by
  have hd := (potential_contDiff hb L).differentiable (by simp) p
  have hp := primitive_hasDerivAt hb.continuous L (p.1 ^ 2 + p.2 ^ 2)
  have hx := hp.comp p.1 ((hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2))
  have hy := hp.comp p.2 ((hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2))
  simp only [Function.comp_def] at hx hy
  apply Prod.ext
  · change fderiv ℝ (potential b L) p (1, 0) = _
    rw [fderiv_first_eq_deriv_slice hd]
    change deriv (fun t => primitive b L (t ^ 2 + p.2 ^ 2)) p.1 = _
    rw [hx.deriv]
    simp only [radialField, J_apply, Prod.smul_fst, smul_eq_mul, Radial.radialY]
    ring
  · change fderiv ℝ (potential b L) p (0, 1) = _
    rw [fderiv_second_eq_deriv_slice hd]
    change deriv (fun t => primitive b L (p.1 ^ 2 + t ^ 2)) p.2 = _
    rw [hy.deriv]
    simp only [radialField, J_apply, Prod.smul_snd, smul_eq_mul, Radial.radialX]
    ring

/-- Complete physical Euler identity in the rotation core, with its
actual pressure potential displayed explicitly. -/
theorem mixed_on_rotation_core_eq_directional_gradient {b : ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (L : ℝ) (U : Plane → Plane) (c z : Plane)
    (hcore : ∀ p ∈ tsupport (translate z (radialField b)), U =ᶠ[𝓝 p] rotationField c)
    (p : Plane) :
    physicalMixed U (translate z (radialField b)) p =
      fderiv ℝ (translate z (radialField b)) p (J (z - c)) +
        planarGradient (translate z (potential b L)) p := by
  rw [mixed_on_rotation_core hb U c z hcore]
  rw [show planarGradient (translate z (potential b L)) p =
    planarGradient (potential b L) (p - z) from planarGradient_translate z (potential b L) p]
  rw [gradient_potential hb]

end ControlFoundations.RigidCore
