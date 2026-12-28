module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevScale
public import FlowAnalysis.EnstrophyEvolution
public import FlowAnalysis.PhysicalDriftLipschitz

@[expose] public section

/-!
# Inhomogeneous Sobolev energy from the actual Laplacian

The zero Fourier mode is retained in these estimates. The L2 term controls
that mode, while the genuine negative Laplacian controls two additional
spatial derivatives. These bounds turn gradient/Stokes energy estimates
into bounds in the project's actual complete Fourier Sobolev spaces.
-/

noncomputable section

namespace FlowAnalysis.SobolevEllipticEnergy

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open TorusLaplacian SobolevScale RealSmoothSobolev ViscousProfiles

theorem frequency_elliptic_bound (k : Frequency) :
    (1 + squaredFrequency k) ^ 2 ≤ 2 * (1 + ‖stokesSymbol k‖ ^ 2) := by
  have hq := squaredFrequency_nonneg k
  have hc : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hs : squaredFrequency k ≤ ‖stokesSymbol k‖ := by
    rw [stokesSymbol_norm]
    exact le_mul_of_one_le_left hq hc
  have hs2 := pow_le_pow_left₀ hq hs 2
  nlinarith [sq_nonneg (squaredFrequency k - 1)]

theorem weighted_elliptic_bound (m : ℕ) (k : Frequency) (z : Coefficient) :
    ‖(sobolevWeight ((m + 2 : ℕ) : ℝ) k : ℂ) • z‖ ^ 2 ≤
      2 * (‖(sobolevWeight (m : ℝ) k : ℂ) • z‖ ^ 2 +
        ‖(sobolevWeight (m : ℝ) k : ℂ) • (stokesSymbol k • z)‖ ^ 2) := by
  rw [weighted_coefficient_norm, weighted_coefficient_norm, weighted_coefficient_norm,
    norm_smul, Nat.cast_add, Nat.cast_ofNat, sobolevWeight_add, sobolevWeight_two]
  calc
    _ = (sobolevWeight (m : ℝ) k * ‖z‖) ^ 2 * (1 + squaredFrequency k) ^ 2 := by ring
    _ ≤ (sobolevWeight (m : ℝ) k * ‖z‖) ^ 2 * (2 * (1 + ‖stokesSymbol k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (frequency_elliptic_bound k) (sq_nonneg _)
    _ = _ := by ring

/-- A dimension-free elliptic estimate in the actual Fourier Sobolev norm. -/
theorem norm_sq_le_add_laplacian (m : ℕ) (u : SmoothVector) :
    ‖ofSmoothVector (m + 2) u‖ ^ 2 ≤
      2 * (‖ofSmoothVector m u‖ ^ 2 + ‖ofSmoothVector m (negativeLaplacianSmooth u)‖ ^ 2) := by
  let x := weighted (m : ℝ) (ofSmoothVector m u)
  let y := weighted (m : ℝ) (ofSmoothVector m (negativeLaplacianSmooth u))
  let z := weighted ((m + 2 : ℕ) : ℝ) (ofSmoothVector (m + 2) u)
  have hx := FourierTranspose.square_summable x
  have hy := FourierTranspose.square_summable y
  have hz := FourierTranspose.square_summable z
  have hpoint (k : Frequency) : ‖z k‖ ^ 2 ≤ 2 * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) := by
    dsimp only [x, y, z]
    simp only [weighted_apply, ofSmoothVector_underlying, negativeLaplacianSmooth_fourier]
    exact weighted_elliptic_bound m k (fourier (vectorL2 u) k)
  have hsum := hz.tsum_le_tsum hpoint ((hx.add hy).mul_left 2)
  rw [tsum_mul_left, hx.tsum_add hy, ← FourierTranspose.norm_sq_eq_tsum,
    ← FourierTranspose.norm_sq_eq_tsum, ← FourierTranspose.norm_sq_eq_tsum] at hsum
  exact hsum

theorem norm_sq_realize_le_add_stokes (m : ℕ) (u : SmoothField) :
    ‖realize (m + 2) u‖ ^ 2 ≤
      2 * (‖realize m u‖ ^ 2 + ‖PhysicalDriftLipschitz.stokes m u‖ ^ 2) := by
  change ‖realize (m + 2) u‖ ^ 2 ≤
    2 * (‖realize m u‖ ^ 2 + ‖viscousSobolev m u (smooth u) (periodic u)‖ ^ 2)
  rw [viscousSobolev_eq_smooth]
  exact norm_sq_le_add_laplacian m (EnstrophyEvolution.smoothQuotient u)

theorem h1_norm_sq_le (u : SmoothField) :
    ‖realize 1 u‖ ^ 2 ≤
      3 * (‖EnstrophyEvolution.velocity u‖ ^ 2 + EnstrophyEvolution.gradientEnergy u) := by
  have h := SobolevProductEstimates.norm_sq_le_three_derivatives 1
    (EnstrophyEvolution.smoothQuotient u)
  simp only [pow_one, List.replicate_succ, List.replicate_zero] at h
  change ‖ofSmoothVector 1 (EnstrophyEvolution.smoothQuotient u)‖ ^ 2 ≤ _
  simpa only [EnstrophyEvolution.velocity, EnstrophyEvolution.gradientEnergy,
    PhysicalEnergy.coordinateL2, add_assoc] using h

theorem h2_norm_sq_le (u : SmoothField) :
    ‖realize 2 u‖ ^ 2 ≤
      2 * (‖EnstrophyEvolution.velocity u‖ ^ 2 + ‖EnstrophyEvolution.stokes u‖ ^ 2) := by
  have h := norm_sq_le_add_laplacian 0 (EnstrophyEvolution.smoothQuotient u)
  change ‖ofSmoothVector 2 (EnstrophyEvolution.smoothQuotient u)‖ ^ 2 ≤
    2 * (‖vectorL2 (EnstrophyEvolution.smoothQuotient u)‖ ^ 2 +
      ‖vectorL2 (negativeLaplacianSmooth (EnstrophyEvolution.smoothQuotient u))‖ ^ 2)
  simpa only [Nat.zero_add, norm_ofSmoothVector_zero] using h

end FlowAnalysis.SobolevEllipticEnergy
