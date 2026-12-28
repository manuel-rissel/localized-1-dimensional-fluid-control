module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalCoreTransport

@[expose] public section

/-!
# The concrete periodic cutoff field has a genuine constant core

The actual three large cutoff vortices are supported in a product-norm ball
of radius `6a`. Their exact linear combination `C_z` is periodized. Under
the explicit size condition `8a < 1`, no other lattice image contributes on
the product ball of radius `2a`, where the actual cutoff formula equals `z`.
Consequently the full physical mixed transport of a centered small vortex
reduces to constant-direction transport whenever its whole planar seed
support lies in that core. All size and support hypotheses are explicit.
-/

noncomputable section

namespace FlowAnalysis.PeriodicCoreField

open Set Filter Cutoff Periodization PeriodicVortices PhysicalStress
open TranslatedInteractions LocalCoreTransport
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The Euclidean cutoff disk implies the required conservative bound in
the ambient product norm, uniformly over the three chosen centers. -/
theorem largeV_support_norm_le {a : ℝ} (ha : 0 < a) (c p : Plane)
    (hc : ‖c‖ ≤ a) (hp : largeV a c.1 c.2 p ≠ 0) : ‖p‖ ≤ 6 * a := by
  have hq := largeV_tsupport_subset a c.1 c.2
    (subset_tsupport (largeV a c.1 c.2) hp)
  change (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ 25 * a ^ 2 at hq
  have hx : |p.1 - c.1| ≤ 5 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (p.2 - c.2)]) (by positivity)
  have hy : |p.2 - c.2| ≤ 5 * a := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (p.1 - c.1)]) (by positivity)
  have hd : ‖p - c‖ ≤ 5 * a := by
    rw [norm_prod_le_iff]
    exact ⟨hx, hy⟩
  have hn : ‖p‖ ≤ ‖p - c‖ + ‖c‖ := by simpa using norm_add_le (p - c) c
  linarith

theorem commonCoreField_support_norm_le {a : ℝ} (ha : 0 < a) (z p : Plane)
    (hp : commonCoreField a z.1 z.2 p ≠ 0) : ‖p‖ ≤ 6 * a := by
  have hc₀ : ‖((0, 0) : Plane)‖ ≤ a := by simpa using ha.le
  have hc₁ : ‖((a, 0) : Plane)‖ ≤ a := by
    rw [norm_prod_le_iff]
    simp only [Real.norm_eq_abs, abs_of_pos ha, norm_zero]
    exact ⟨le_rfl, ha.le⟩
  have hc₂ : ‖((0, a) : Plane)‖ ≤ a := by
    rw [norm_prod_le_iff]
    simp only [Real.norm_eq_abs, abs_of_pos ha, norm_zero]
    exact ⟨ha.le, le_rfl⟩
  by_contra hn
  have h₀ : largeV a 0 0 p = 0 := by
    by_contra h
    exact hn (largeV_support_norm_le ha (0, 0) p hc₀ h)
  have h₁ : largeV a a 0 p = 0 := by
    by_contra h
    exact hn (largeV_support_norm_le ha (a, 0) p hc₁ h)
  have h₂ : largeV a 0 a p = 0 := by
    by_contra h
    exact hn (largeV_support_norm_le ha (0, a) p hc₂ h)
  exact hp (by simp [commonCoreField, h₀, h₁, h₂])

theorem commonCoreField_hasCompactSupport {a : ℝ} (ha : 0 < a) (z : Plane) :
    HasCompactSupport (commonCoreField a z.1 z.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (6 * a))
  intro p hp
  simpa only [Metric.mem_closedBall, dist_zero_right] using commonCoreField_support_norm_le ha z p hp

theorem commonCoreField_contDiff {a : ℝ} (ha : 0 < a) (z : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (commonCoreField a z.1 z.2) :=
  (((largeV_contDiff ha 0 a).sub (largeV_contDiff ha 0 0)).const_smul (z.1 / a)).sub
    (((largeV_contDiff ha a 0).sub (largeV_contDiff ha 0 0)).const_smul (z.2 / a))

theorem largeV_centered_divergence {a : ℝ} (ha : 0 < a) (p : Plane) :
    divergence (largeV a 0 0) p = 0 := by
  rw [VortexTransport.divergence_eq_slices ((largeV_contDiff ha 0 0).differentiable (by simp) p)]
  simpa only [largeV, sub_zero, Radial.radialX, Radial.radialY] using
    Radial.radial_divergence_zero
      ((rho_contDiff ha).differentiable (by simp) (p.1 ^ 2 + p.2 ^ 2))

/-- Every actual large radial cutoff profile is solenoidal, including the
two translated centers used to construct the constant-core combination. -/
theorem largeV_divergence {a : ℝ} (ha : 0 < a) (c p : Plane) :
    divergence (largeV a c.1 c.2) p = 0 := by
  have heq : largeV a c.1 c.2 = fun q => largeV a 0 0 (q + -c) := by
    funext q
    simp only [largeV, Prod.fst_add, Prod.fst_neg, Prod.snd_add, Prod.snd_neg,
      sub_eq_add_neg, neg_zero, add_zero]
  rw [heq, VortexTransport.divergence_translate]
  exact largeV_centered_divergence ha _

theorem divergence_sub {U V : Plane → Plane}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V) (p : Plane) :
    divergence (fun q => U q - V q) p = divergence U p - divergence V p := by
  simp only [divergence, directional, Prod.fst_sub, Prod.snd_sub]
  rw [fderiv_fun_sub (hU.fst.differentiable (by simp) p) (hV.fst.differentiable (by simp) p),
    fderiv_fun_sub (hU.snd.differentiable (by simp) p) (hV.snd.differentiable (by simp) p)]
  simp only [sub_apply]
  ring

theorem divergence_const_smul {U : Plane → Plane}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (κ : ℝ) (p : Plane) :
    divergence (fun q => κ • U q) p = κ * divergence U p := by
  change directional (fun q => κ * (U q).1) (1, 0) p +
    directional (fun q => κ * (U q).2) (0, 1) p = _
  rw [VortexTransport.directional_const_mul hU.fst,
    VortexTransport.directional_const_mul hU.snd]
  change κ * directional (fun q => (U q).1) (1, 0) p +
    κ * directional (fun q => (U q).2) (0, 1) p = _
  rw [← mul_add]
  rfl

theorem commonCoreField_divergence {a : ℝ} (ha : 0 < a) (z p : Plane) :
    divergence (commonCoreField a z.1 z.2) p = 0 := by
  change divergence (fun q => (z.1 / a) • (largeV a 0 a q - largeV a 0 0 q) -
    (z.2 / a) • (largeV a a 0 q - largeV a 0 0 q)) p = 0
  rw [divergence_sub
    (((largeV_contDiff ha 0 a).sub (largeV_contDiff ha 0 0)).const_smul (z.1 / a))
    (((largeV_contDiff ha a 0).sub (largeV_contDiff ha 0 0)).const_smul (z.2 / a)),
    divergence_const_smul ((largeV_contDiff ha 0 a).sub (largeV_contDiff ha 0 0)),
    divergence_const_smul ((largeV_contDiff ha a 0).sub (largeV_contDiff ha 0 0)),
    divergence_sub (largeV_contDiff ha 0 a) (largeV_contDiff ha 0 0),
    divergence_sub (largeV_contDiff ha a 0) (largeV_contDiff ha 0 0)]
  rw [largeV_divergence ha (0, a), largeV_divergence ha (a, 0),
    largeV_centered_divergence ha]
  ring

/-- The actual periodization of the construction's explicit three-profile
linear combination. -/
def periodicCoreField (a : ℝ) (z : Plane) : Plane → Plane :=
  periodizeVector 1 (commonCoreField a z.1 z.2)

theorem periodicCoreField_contDiff {a : ℝ} (ha : 0 < a) (z : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicCoreField a z) :=
  periodizeVector_contDiff_of_compact zero_lt_one (commonCoreField_hasCompactSupport ha z)
    (commonCoreField_contDiff ha z)

theorem periodicCoreField_periodic (a : ℝ) (z p : Plane) (n : Lattice) :
    periodicCoreField a z (p + shift 1 n) = periodicCoreField a z p :=
  periodizeVector_shift 1 (commonCoreField a z.1 z.2) p n

/-- The actual periodic background is globally solenoidal, proved from
its actual cutoff components and the periodization derivative theorem. -/
theorem periodicCoreField_divergence {a : ℝ} (ha : 0 < a) (z p : Plane) :
    divergence (periodicCoreField a z) p = 0 :=
  VortexTransport.divergence_periodizeVector_zero zero_lt_one
    (commonCoreField_contDiff ha z) (commonCoreField_support_norm_le ha z)
    (commonCoreField_divergence ha z) p

theorem scaled_periodicCoreField_divergence {a : ℝ} (ha : 0 < a)
    (κ : ℝ) (z p : Plane) : divergence (fun q => κ • periodicCoreField a z q) p = 0 := by
  rw [divergence_const_smul (periodicCoreField_contDiff ha z),
    periodicCoreField_divergence ha, mul_zero]

/-- No nonzero lattice image contributes anywhere on the chosen core. -/
theorem periodicCoreField_eq_planar {a : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (z p : Plane) (hp : ‖p‖ < 2 * a) :
    periodicCoreField a z p = commonCoreField a z.1 z.2 p := by
  have hm : 6 * a + ‖p‖ < 1 := by linarith
  ext
  · exact periodize_eq_of_support_margin zero_lt_one
      (fst_support_bound (commonCoreField_support_norm_le ha z)) p hm
  · exact periodize_eq_of_support_margin zero_lt_one
      (snd_support_bound (commonCoreField_support_norm_le ha z)) p hm

/-- The concrete periodic profile is exactly the prescribed constant
vector on an open core, with all cutoff and periodization facts proved. -/
theorem periodicCoreField_eq_on_core {a : ℝ} (ha : 0 < a) (hsmall : 8 * a < 1)
    (z p : Plane) (hp : p ∈ Metric.ball (0 : Plane) (2 * a)) :
    periodicCoreField a z p = z := by
  have hpn : ‖p‖ < 2 * a := by simpa only [Metric.mem_ball, dist_zero_right] using hp
  rw [periodicCoreField_eq_planar ha hsmall z p hpn]
  apply commonCoreField_eq ha
  have hx : |p.1| ≤ 2 * a := (norm_fst_le p).trans hpn.le
  have hy : |p.2| ≤ 2 * a := (norm_snd_le p).trans hpn.le
  have hx2 : p.1 ^ 2 ≤ (2 * a) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p.1) (by positivity)).mpr hx
  have hy2 : p.2 ^ 2 ≤ (2 * a) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p.2) (by positivity)).mpr hy
  nlinarith [sq_nonneg a]

/-- The whole translated seed is contained in the core under its explicit
strict margin, and the concrete periodic background is locally constant
on a neighborhood of every point of that support. -/
theorem periodicCoreField_locally_constant_on_seed {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R) (z q : Plane)
    (hmargin : ‖q‖ + R < 2 * a) :
    ∀ p ∈ tsupport (TranslatedInteractions.translate q (smallW R)),
      periodicCoreField a z =ᶠ[𝓝 p] fun _ => z :=
  locally_constant_on_tsupport_of_open Metric.isOpen_ball
    (translated_seed_tsupport_subset_ball hR q hmargin)
    (fun p hp => periodicCoreField_eq_on_core ha hsmall z p hp)

/-- Scalar time amplitudes preserve the concrete constant-core identity. -/
theorem scaled_periodicCoreField_locally_constant_on_seed {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R) (κ : ℝ) (z q : Plane)
    (hmargin : ‖q‖ + R < 2 * a) :
    ∀ p ∈ tsupport (TranslatedInteractions.translate q (smallW R)),
      (fun x => κ • periodicCoreField a z x) =ᶠ[𝓝 p] fun _ => κ • z := by
  intro p hp
  filter_upwards [periodicCoreField_locally_constant_on_seed ha hsmall hR z q hmargin p hp]
    with x hx
  exact congrArg (fun v : Plane => κ • v) hx

/-- Every center on the closed line segment from zero to z has the same
strict support margin once that margin is imposed at z. -/
theorem segment_center_margin {a R θ : ℝ} (z : Plane)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hz : ‖z‖ + R < 2 * a) :
    ‖θ • z‖ + R < 2 * a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ₀]
  have h := mul_le_mul_of_nonneg_right hθ₁ (norm_nonneg z)
  nlinarith

/-- The full physical symmetrized interaction with the actual centered
periodic vortex is exactly its constant-direction derivative. -/
theorem centeredVortex_full_transport {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R) (κ : ℝ) (z q p : Plane)
    (hmargin : ‖q‖ + R < 2 * a) :
    transport (fun x => κ • periodicCoreField a z x) (centeredVortex 1 R q) p +
      transport (centeredVortex 1 R q) (fun x => κ • periodicCoreField a z x) p =
      fderiv ℝ (centeredVortex 1 R q) p (κ • z) := by
  apply centeredVortex_transport_of_planar_core zero_lt_one hR
    (((periodicCoreField_contDiff ha z).const_smul κ).differentiable (by simp))
    (fun x n => by rw [periodicCoreField_periodic])
    (scaled_periodicCoreField_locally_constant_on_seed ha hsmall hR κ z q hmargin)

/-- The actual time-dependent centered vortex solves the full physical
linearized transport equation for the actual cutoff background. -/
theorem moving_centeredVortex_equation {a R : ℝ}
    (ha : 0 < a) (hsmall : 8 * a < 1) (hR : 0 < R)
    {q : ℝ → Plane} {κ t : ℝ} (z : Plane) (hq : HasDerivAt q (κ • z) t)
    (hmargin : ‖q t‖ + R < 2 * a) (p : Plane) :
    deriv (fun r => centeredVortex 1 R (q r) p) t +
      transport (fun x => κ • periodicCoreField a z x) (centeredVortex 1 R (q t)) p +
      transport (centeredVortex 1 R (q t)) (fun x => κ • periodicCoreField a z x) p = 0 := by
  rw [(hasDerivAt_centeredVortex zero_lt_one hR hq p).deriv, add_assoc,
    centeredVortex_full_transport ha hsmall hR κ z (q t) p hmargin]
  exact neg_add_cancel _

end FlowAnalysis.PeriodicCoreField
