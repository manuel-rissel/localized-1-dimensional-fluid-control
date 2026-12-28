module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ShiftedRemainderFromFree

@[expose] public section

/-!
# Uniform affine approximation along the actual shifted free pulse

The shifted high-energy estimate is applied to the remainder
extracted from an actual physical free trajectory. The genuine rescaled
equation and the actual lower-order operator bounds then control the whole
path, not only its final endpoint. The uniform bound on the unknown
remainder is derived from the equation and the fixed initial value.
-/

noncomputable section

namespace FlowAnalysis.ShiftedRemainderEstimate

open Set RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalStress
open PhysicalScaling ShiftedPhysicalScaling ShiftedHighBound PhysicalPulseBounds
open PhysicalQuadratic ShiftedRemainderFromFree

abbrev Plane := ℝ × ℝ

/-- The actual remainder follows its affine comparison path with a
square-root error, including the exact factor of rescaled elapsed time. -/
theorem affine_error_le_mul_time_of_physical_free_sqrt
    (m n : ℕ) (hn : 4 ≤ n) (hmn : m + 2 ≤ n)
    (ζ v : SmoothField) (u : ℝ → SmoothField) {δ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν)
    (hζd : ∀ p, divergence (ζ : Plane → Plane) p = 0)
    (hud : ∀ t p, divergence (u t : Plane → Plane) p = 0)
    (hstart : u 0 = v + (Real.sqrt δ)⁻¹ • ζ)
    (hsmall : δ ≤ shiftedThreshold n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖)
    (htime_m : ∀ t ∈ Icc (0 : ℝ) δ,
      DifferentiableAt ℝ (fun s => realize m (u s)) t)
    (htime_n : ∀ t ∈ Icc (0 : ℝ) δ,
      DifferentiableAt ℝ (fun s => realize n (u s)) t)
    (hfree_m : ∀ t ∈ Icc (0 : ℝ) δ,
      navierStokesResidual m (u t) (smooth _) (periodic _)
        (deriv (fun s => realize m (u s)) t) 0 ν = 0)
    (hfree_n : ∀ t ∈ Icc (0 : ℝ) δ,
      navierStokesResidual n (u t) (smooth _) (periodic _)
        (deriv (fun s => realize n (u s)) t) 0 ν = 0) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      ‖realize m (remainder ζ u (Real.sqrt δ) r) -
        (realize m v - r • selfConvection m ζ (smooth ζ) (periodic ζ))‖ ≤
      (Real.sqrt δ * shiftedConstant m ν ‖realize (m + 2) ζ‖
        (shiftedUniformBound n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖)) * r := by
  let w : ℝ → SmoothField := remainder ζ u (Real.sqrt δ)
  let d : ℝ → Sobolev (m : ℝ) :=
    fun r => δ • deriv (fun s => realize m (u s)) (δ * r)
  let M := shiftedUniformBound n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖
  have hhigh := high_norm_le_of_physical_free_sqrt n hn ζ v u hδ hν hζd hud
    hstart hsmall htime_n hfree_n
  have hlow (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖realize (m + 2) (w r)‖ ≤ M :=
    (SobolevScale.norm_ofSmoothVector_mono hmn
      (SobolevLens.ofPeriodicPlanar (w r) (smooth _) (periodic _))).trans (hhigh r hr)
  have hδ₁ : δ ≤ 1 :=
    hsmall.trans (shiftedThreshold_le_one n ζ (smooth ζ) (periodic ζ) ν _)
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => realize m (w s)) (d r) r := by
    have h := remainder_hasDerivAt m ζ u (Real.sqrt δ) r
      (deriv (fun s => realize m (u s)) (δ * r))
      (by simpa only [Real.sq_sqrt hδ.le] using
        (htime_m (δ * r) (scaled_time_mem hδ.le hr)).hasDerivAt)
    simpa only [Real.sq_sqrt hδ.le] using h
  have heq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      d r + selfConvection m ζ (smooth ζ) (periodic ζ) =
        -shiftedResidual m ζ (w r) (smooth ζ) (smooth _) (periodic ζ) (periodic _)
          (Real.sqrt δ) ν := by
    apply remainder_equation_of_free m (ζ : Plane → Plane) (fun s => (w s : Plane → Plane))
      (smooth ζ) (fun s => smooth (w s)) (periodic ζ) (fun s => periodic (w s))
      (d r) (Real.sqrt δ) ν r (Real.sqrt_ne_zero'.mpr hδ) (hd r hr)
    apply shifted_free_equation m ζ u (Real.sqrt_ne_zero'.mpr hδ) ν
    apply hfree_m
    simpa only [Real.sq_sqrt hδ.le] using scaled_time_mem hδ.le hr
  have hb (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      ‖shiftedResidual m ζ (w r) (smooth ζ) (smooth _) (periodic ζ) (periodic _)
        (Real.sqrt δ) ν‖ ≤
      Real.sqrt δ * shiftedConstant m ν ‖realize (m + 2) ζ‖ M :=
    norm_shiftedResidual_le_sqrt m ζ (w r) (smooth ζ) (smooth _)
      (periodic ζ) (periodic _) ⟨hδ.le, hδ₁⟩ hν (hlow r ⟨hr.1, hr.2.le⟩)
  have h := norm_error_le_of_residual hd heq hb
  have hzero : realize m (w 0) = realize m v :=
    realize_remainder_initial m ζ v u (Real.sqrt δ) hstart
  simpa only [hzero] using h

/-- A uniform-in-time version with the same constant chosen from fixed data. -/
theorem affine_error_le_of_physical_free_sqrt
    (m n : ℕ) (hn : 4 ≤ n) (hmn : m + 2 ≤ n)
    (ζ v : SmoothField) (u : ℝ → SmoothField) {δ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν)
    (hζd : ∀ p, divergence (ζ : Plane → Plane) p = 0)
    (hud : ∀ t p, divergence (u t : Plane → Plane) p = 0)
    (hstart : u 0 = v + (Real.sqrt δ)⁻¹ • ζ)
    (hsmall : δ ≤ shiftedThreshold n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖)
    (htime_m : ∀ t ∈ Icc (0 : ℝ) δ,
      DifferentiableAt ℝ (fun s => realize m (u s)) t)
    (htime_n : ∀ t ∈ Icc (0 : ℝ) δ,
      DifferentiableAt ℝ (fun s => realize n (u s)) t)
    (hfree_m : ∀ t ∈ Icc (0 : ℝ) δ,
      navierStokesResidual m (u t) (smooth _) (periodic _)
        (deriv (fun s => realize m (u s)) t) 0 ν = 0)
    (hfree_n : ∀ t ∈ Icc (0 : ℝ) δ,
      navierStokesResidual n (u t) (smooth _) (periodic _)
        (deriv (fun s => realize n (u s)) t) 0 ν = 0) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      ‖realize m (remainder ζ u (Real.sqrt δ) r) -
        (realize m v - r • selfConvection m ζ (smooth ζ) (periodic ζ))‖ ≤
      Real.sqrt δ * shiftedConstant m ν ‖realize (m + 2) ζ‖
        (shiftedUniformBound n ζ (smooth ζ) (periodic ζ) ν ‖realize n v‖) := by
  intro r hr
  apply (affine_error_le_mul_time_of_physical_free_sqrt m n hn hmn ζ v u hδ hν
    hζd hud hstart hsmall htime_m htime_n hfree_m hfree_n r hr).trans
  apply mul_le_of_le_one_right _ hr.2
  exact mul_nonneg (Real.sqrt_nonneg δ)
    (shiftedConstant_nonneg m hν (norm_nonneg _)
      (shiftedUniformBound_nonneg n ζ (smooth ζ) (periodic ζ) ν _))

end FlowAnalysis.ShiftedRemainderEstimate
