module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ShiftedHighBound
public import FlowAnalysis.RealSmoothSobolev

@[expose] public section

/-!
# The actual shifted remainder extracted from a physical free trajectory

Given an actual smooth periodic velocity curve `u`, the remainder is defined
by the physical formula `u (sigma^2 * r) - sigma^{-1} * zeta`. All spatial
properties, its genuine Sobolev derivative, recovery of the original physical
curve, and the initial cancellation are proved from this definition. Thus
the shifted high-bound theorem can be applied directly to free
trajectory data without supplying a separately chosen remainder family.

Existence and the stated time regularity of the actual free trajectory are
explicit inputs to this remainder estimate.
-/

noncomputable section

namespace FlowAnalysis.ShiftedRemainderFromFree

open Set RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalStress
open PhysicalScaling ShiftedPhysicalScaling ShiftedHighBound

abbrev Plane := ℝ × ℝ

theorem divergence_sub (u v : SmoothField) (p : Plane) :
    divergence (u - v : SmoothField) p = divergence (u : Plane → Plane) p -
      divergence (v : Plane → Plane) p :=
  PeriodicCoreField.divergence_sub (smooth u) (smooth v) p

theorem divergence_smul (c : ℝ) (u : SmoothField) (p : Plane) :
    divergence (c • u : SmoothField) p = c * divergence (u : Plane → Plane) p :=
  PeriodicCoreField.divergence_const_smul (smooth u) c p

theorem divergence_add (u v : SmoothField) (p : Plane) :
    divergence (u + v : SmoothField) p = divergence (u : Plane → Plane) p +
      divergence (v : Plane → Plane) p := by
  have he : u + v = u - (-1 : ℝ) • v := by module
  rw [he, divergence_sub, divergence_smul]
  ring

/-- The remainder is extracted from the supplied physical trajectory. -/
def remainder (ζ : SmoothField) (u : ℝ → SmoothField) (σ r : ℝ) : SmoothField :=
  u (σ ^ 2 * r) - σ⁻¹ • ζ

theorem remainder_apply (ζ : SmoothField) (u : ℝ → SmoothField) (σ r : ℝ) (p : Plane) :
    (remainder ζ u σ r : Plane → Plane) p =
      (u (σ ^ 2 * r) : Plane → Plane) p - σ⁻¹ • (ζ : Plane → Plane) p := rfl

theorem realize_remainder (m : ℕ) (ζ : SmoothField) (u : ℝ → SmoothField) (σ r : ℝ) :
    realize m (remainder ζ u σ r) =
      realize m (u (σ ^ 2 * r)) - σ⁻¹ • realize m ζ := by
  exact (realize m).map_sub _ _ |>.trans (by rw [map_smul])

/-- Solenoidality follows from the actual subtraction and spatial derivative. -/
theorem remainder_divergence (ζ : SmoothField) (u : ℝ → SmoothField) (σ r : ℝ)
    (hζd : ∀ p, divergence (ζ : Plane → Plane) p = 0)
    (hud : ∀ t p, divergence (u t : Plane → Plane) p = 0) (p : Plane) :
    divergence (remainder ζ u σ r : Plane → Plane) p = 0 := by
  change divergence (fun q => (u (σ ^ 2 * r) : Plane → Plane) q -
    σ⁻¹ • (ζ : Plane → Plane) q) p = 0
  rw [PeriodicCoreField.divergence_sub (smooth _) (contDiff_const.fun_smul (smooth ζ)),
    PeriodicCoreField.divergence_const_smul (smooth ζ), hud, hζd, mul_zero, sub_zero]

/-- Initial large translations cancel exactly as physical fields. -/
theorem remainder_initial (ζ v : SmoothField) (u : ℝ → SmoothField) (σ : ℝ)
    (hstart : u 0 = v + σ⁻¹ • ζ) : remainder ζ u σ 0 = v := by
  simp only [remainder, mul_zero, hstart, add_sub_cancel_right]

theorem realize_remainder_initial (m : ℕ) (ζ v : SmoothField)
    (u : ℝ → SmoothField) (σ : ℝ) (hstart : u 0 = v + σ⁻¹ • ζ) :
    realize m (remainder ζ u σ 0) = realize m v := by
  rw [remainder_initial ζ v u σ hstart]

/-- The actual physical curve is recovered at every physical time. -/
theorem shiftedField_recovery (ζ : SmoothField) (u : ℝ → SmoothField)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    shiftedField (ζ : Plane → Plane) (fun r => (remainder ζ u σ r : Plane → Plane)) σ t =
      (u t : Plane → Plane) := by
  have ht : σ ^ 2 * (t / σ ^ 2) = t := by field_simp
  funext p
  change σ⁻¹ • (ζ : Plane → Plane) p +
    ((u (σ ^ 2 * (t / σ ^ 2)) : Plane → Plane) p - σ⁻¹ • (ζ : Plane → Plane) p) = _
  rw [ht]
  abel

/-- Recovery is exact in the original actual Sobolev spaces too. -/
theorem shiftedSobolev_recovery (m : ℕ) (ζ : SmoothField) (u : ℝ → SmoothField)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    shiftedSobolev m (ζ : Plane → Plane)
      (fun r => (remainder ζ u σ r : Plane → Plane)) (smooth ζ)
      (fun r => smooth (remainder ζ u σ r)) (periodic ζ)
      (fun r => periodic (remainder ζ u σ r)) σ t = realize m (u t) := by
  apply planarSobolev_congr
  exact shiftedField_recovery ζ u hσ t

theorem shiftedSobolev_curve_recovery (m : ℕ) (ζ : SmoothField) (u : ℝ → SmoothField)
    {σ : ℝ} (hσ : σ ≠ 0) :
    shiftedSobolev m (ζ : Plane → Plane)
      (fun r => (remainder ζ u σ r : Plane → Plane)) (smooth ζ)
      (fun r => smooth (remainder ζ u σ r)) (periodic ζ)
      (fun r => periodic (remainder ζ u σ r)) σ = fun t => realize m (u t) :=
  funext (shiftedSobolev_recovery m ζ u hσ)

/-- The physical time chain rule gives the true rescaled derivative. -/
theorem remainder_hasDerivAt (m : ℕ) (ζ : SmoothField) (u : ℝ → SmoothField)
    (σ r : ℝ) (udot : Sobolev (m : ℝ))
    (hu : HasDerivAt (fun t => realize m (u t)) udot (σ ^ 2 * r)) :
    HasDerivAt (fun t => realize m (remainder ζ u σ t)) (σ ^ 2 • udot) r := by
  have hd : HasDerivAt (fun t : ℝ => σ ^ 2 * t) (σ ^ 2) r := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id r).const_mul (σ ^ 2)
  have h := (hu.scomp r hd).sub_const (σ⁻¹ • realize m ζ)
  simpa only [Function.comp_def, realize_remainder] using h

/-- Rescaled times in the unit interval lie in the physical solution interval. -/
theorem scaled_time_mem {δ r : ℝ} (hδ : 0 ≤ δ) (hr : r ∈ Icc (0 : ℝ) 1) :
    δ * r ∈ Icc (0 : ℝ) δ :=
  ⟨mul_nonneg hδ hr.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hδ⟩

/-- The free equation of the original physical curve transfers to the
recovered shifted curve, including its actual temporal derivative. -/
theorem shifted_free_equation (m : ℕ) (ζ : SmoothField) (u : ℝ → SmoothField)
    {σ : ℝ} (hσ : σ ≠ 0) (ν t : ℝ)
    (hfree : navierStokesResidual m (u t) (smooth _) (periodic _)
      (deriv (fun s => realize m (u s)) t) 0 ν = 0) :
    navierStokesResidual m
      (shiftedField (ζ : Plane → Plane) (fun r => (remainder ζ u σ r : Plane → Plane)) σ t)
      (shiftedField_contDiff (smooth ζ) (fun r => smooth (remainder ζ u σ r)) σ t)
      (shiftedField_periodic (periodic ζ) (fun r => periodic (remainder ζ u σ r)) σ t)
      (deriv (shiftedSobolev m (ζ : Plane → Plane)
        (fun r => (remainder ζ u σ r : Plane → Plane)) (smooth ζ)
        (fun r => smooth (remainder ζ u σ r)) (periodic ζ)
        (fun r => periodic (remainder ζ u σ r)) σ) t) 0 ν = 0 := by
  simpa only [shiftedField_recovery ζ u hσ,
    shiftedSobolev_curve_recovery m ζ u hσ] using hfree

/-- The free endpoint map needs only agree with this actual physical curve. -/
theorem shifted_endpoint_compatibility (m : ℕ) (ζ : SmoothField)
    (u : ℝ → SmoothField) (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    {σ : ℝ} (hσ : σ ≠ 0)
    (hendpoint : Φ (σ ^ 2) (realize m (u 0)) = realize m (u (σ ^ 2))) :
    Φ (σ ^ 2) (shiftedSobolev m (ζ : Plane → Plane)
      (fun r => (remainder ζ u σ r : Plane → Plane)) (smooth ζ)
      (fun r => smooth (remainder ζ u σ r)) (periodic ζ)
      (fun r => periodic (remainder ζ u σ r)) σ 0) =
      shiftedSobolev m (ζ : Plane → Plane)
        (fun r => (remainder ζ u σ r : Plane → Plane)) (smooth ζ)
        (fun r => smooth (remainder ζ u σ r)) (periodic ζ)
        (fun r => periodic (remainder ζ u σ r)) σ (σ ^ 2) := by
  simpa only [shiftedSobolev_recovery m ζ u hσ] using hendpoint

/-- The ideal quadratic word is exactly the endpoint of the remainder
extracted from its actual physical free trajectory. -/
theorem quadraticWord_eq_extracted_endpoint (m : ℕ) (ζ v : SmoothField)
    (u : ℝ → SmoothField) (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    {δ : ℝ} (hδ : 0 < δ)
    (hstart : u 0 = v + (Real.sqrt δ)⁻¹ • ζ)
    (hendpoint : Φ δ (realize m (u 0)) = realize m (u δ)) :
    QuadraticAvailability.quadraticWord Φ δ (realize m ζ) (realize m v) =
      realize m (remainder ζ u (Real.sqrt δ) 1) := by
  have hzero : realize m (u 0) = realize m v + (Real.sqrt δ)⁻¹ • realize m ζ := by
    rw [hstart, map_add, map_smul]
  rw [QuadraticAvailability.quadraticWord_apply, ← hzero, hendpoint,
    realize_remainder, mul_one, Real.sq_sqrt hδ.le]

/-- The high bound applies directly to the actual physical free trajectory.
All constants are chosen from the fixed shift, viscosity and initial field;
there is no assumed bound on the evolving remainder. -/
theorem high_norm_le_of_physical_free (n : ℕ) (hn : 4 ≤ n)
    (ζ v : SmoothField) (u : ℝ → SmoothField) {σ ν : ℝ}
    (hσ : 0 < σ) (hν : 0 ≤ ν)
    (hζd : ∀ p, divergence (ζ : Plane → Plane) p = 0)
    (hud : ∀ t p, divergence (u t : Plane → Plane) p = 0)
    (hstart : u 0 = v + σ⁻¹ • ζ)
    (hsmall : σ ^ 2 ≤ shiftedThreshold n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖)
    (htime : ∀ t ∈ Icc (0 : ℝ) (σ ^ 2),
      DifferentiableAt ℝ (fun s => realize n (u s)) t)
    (hfree : ∀ t ∈ Icc (0 : ℝ) (σ ^ 2),
      navierStokesResidual n (u t) (smooth _) (periodic _)
        (deriv (fun s => realize n (u s)) t) 0 ν = 0) :
    ∀ r ∈ Icc (0 : ℝ) 1, ‖realize n (remainder ζ u σ r)‖ ≤
      shiftedUniformBound n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖ := by
  have hσ₁ : σ ≤ 1 := by
    have hs := hsmall.trans (shiftedThreshold_le_one n ζ (smooth ζ) (periodic ζ) ν _)
    nlinarith
  apply shifted_high_norm_le_of_free n hn (ζ : Plane → Plane)
    (fun r => (remainder ζ u σ r : Plane → Plane)) (smooth ζ)
    (fun r => smooth (remainder ζ u σ r)) (periodic ζ)
    (fun r => periodic (remainder ζ u σ r)) hζd
    (fun r p => remainder_divergence ζ u σ r hζd hud p)
    (fun r => σ ^ 2 • deriv (fun s => realize n (u s)) (σ ^ 2 * r))
    hσ hσ₁ hν (norm_nonneg _) hsmall
  · intro r hr
    exact remainder_hasDerivAt n ζ u σ r _
      (htime (σ ^ 2 * r) (scaled_time_mem (sq_nonneg σ) hr)).hasDerivAt
  · change ‖realize n (remainder ζ u σ 0)‖ ≤ _
    rw [realize_remainder_initial n ζ v u σ hstart]
  · intro r hr
    exact shifted_free_equation n ζ u (ne_of_gt hσ) ν (σ ^ 2 * r)
      (hfree (σ ^ 2 * r) (scaled_time_mem (sq_nonneg σ) hr))

/-- The physical-time delta version uses the actual square-root amplitude. -/
theorem high_norm_le_of_physical_free_sqrt (n : ℕ) (hn : 4 ≤ n)
    (ζ v : SmoothField) (u : ℝ → SmoothField) {δ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν)
    (hζd : ∀ p, divergence (ζ : Plane → Plane) p = 0)
    (hud : ∀ t p, divergence (u t : Plane → Plane) p = 0)
    (hstart : u 0 = v + (Real.sqrt δ)⁻¹ • ζ)
    (hsmall : δ ≤ shiftedThreshold n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖)
    (htime : ∀ t ∈ Icc (0 : ℝ) δ,
      DifferentiableAt ℝ (fun s => realize n (u s)) t)
    (hfree : ∀ t ∈ Icc (0 : ℝ) δ,
      navierStokesResidual n (u t) (smooth _) (periodic _)
        (deriv (fun s => realize n (u s)) t) 0 ν = 0) :
    ∀ r ∈ Icc (0 : ℝ) 1, ‖realize n (remainder ζ u (Real.sqrt δ) r)‖ ≤
      shiftedUniformBound n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖ := by
  apply high_norm_le_of_physical_free n hn ζ v u (Real.sqrt_pos.mpr hδ) hν
    hζd hud hstart
  · simpa only [Real.sq_sqrt hδ.le] using hsmall
  · simpa only [Real.sq_sqrt hδ.le] using htime
  · simpa only [Real.sq_sqrt hδ.le] using hfree

end FlowAnalysis.ShiftedRemainderFromFree
