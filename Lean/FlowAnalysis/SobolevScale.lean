module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusLaplacian
public import FlowAnalysis.ViscousProfiles

@[expose] public section

/-!
# Genuine Sobolev order embeddings and derivative-loss estimates

The order embeddings retain the actual underlying torus L² function and
are contractions for the weighted Fourier norms. Derivative estimates
below concern the independently defined physical derivatives on smooth
quotient fields. Every derivative is charged its spatial order; no
bounded differential operator on one unchanged Sobolev space is asserted.
-/

noncomputable section

namespace FlowAnalysis.SobolevScale

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open TorusDerivatives TorusSolenoidal TorusLaplacian FourierSobolevEnergy
open scoped ENNReal

theorem squaredFrequency_nonneg (k : Frequency) : 0 ≤ squaredFrequency k := by
  rw [squaredFrequency_coordinates]
  positivity

theorem one_le_frequencyBase (k : Frequency) : 1 ≤ 1 + squaredFrequency k := by
  linarith [squaredFrequency_nonneg k]

theorem sobolevWeight_mono {s t : ℝ} (hst : s ≤ t) (k : Frequency) :
    sobolevWeight s k ≤ sobolevWeight t k := by
  exact Real.rpow_le_rpow_of_exponent_le (one_le_frequencyBase k) (by linarith)

theorem weighted_coefficient_norm (s : ℝ) (k : Frequency) (v : Coefficient) :
    ‖(sobolevWeight s k : ℂ) • v‖ = sobolevWeight s k * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevWeight_pos s k)]

/-- Comparison of actual ℓ² norms from pointwise coefficient norm bounds. -/
theorem fourierL2_norm_le (u v : FourierL2) (h : ∀ k, ‖u k‖ ≤ ‖v k‖) :
    ‖u‖ ≤ ‖v‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal)
    (norm_nonneg _)
  intro s
  exact (Finset.sum_le_sum (fun k _ => Real.rpow_le_rpow (norm_nonneg _)
    (h k) (by norm_num))).trans
    (lp.sum_rpow_le_norm_rpow (by norm_num) v s)

theorem hasOrder_mono {s t : ℝ} (hst : s ≤ t) {u : TorusL2}
    (hu : HasOrder t u) : HasOrder s u := by
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) (hu.summable (by norm_num))
  apply Real.rpow_le_rpow (norm_nonneg _)
  · rw [weighted_coefficient_norm, weighted_coefficient_norm]
    exact mul_le_mul_of_nonneg_right (sobolevWeight_mono hst k) (norm_nonneg _)
  · norm_num

theorem norm_eq_underlying_of_order_zero {s : ℝ} (hs : s = 0) (u : Sobolev s) :
    ‖u‖ = ‖u.1‖ := by
  rw [← fourier.norm_map u.1]
  rw [norm_eq_weighted]
  congr 1
  apply lp.ext
  funext k
  simp only [weighted_apply, sobolevWeight, hs, zero_div, Real.rpow_zero,
    Complex.ofReal_one, one_smul]

theorem norm_zero_eq_underlying (u : Sobolev 0) : ‖u‖ = ‖u.1‖ :=
  norm_eq_underlying_of_order_zero rfl u

theorem norm_ofSmoothVector_zero (u : SmoothVector) :
    ‖ofSmoothVector 0 u‖ = ‖vectorL2 u‖ := by
  simpa only [ofSmoothVector_underlying] using
    norm_eq_underlying_of_order_zero (by norm_num : ((0 : ℕ) : ℝ) = 0) (ofSmoothVector 0 u)

/-- A multiplier estimate between two actual weighted function norms. The
Fourier identity and its weight bound are explicit mathematical inputs. -/
theorem norm_le_of_multiplier {s t C : ℝ} (v : Sobolev s) (u : Sobolev t)
    (q : Frequency → ℂ) (hC : 0 ≤ C)
    (hcoeff : ∀ k, fourier v.1 k = q k • fourier u.1 k)
    (hbound : ∀ k, sobolevWeight s k * ‖q k‖ ≤ C * sobolevWeight t k) :
    ‖v‖ ≤ C * ‖u‖ := by
  have h : ‖weighted s v‖ ≤ ‖C • weighted t u‖ := by
    apply fourierL2_norm_le
    intro k
    simp only [weighted_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hC]
    rw [hcoeff k, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sobolevWeight_pos s k), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sobolevWeight_pos t k)]
    nlinarith [mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg (fourier u.1 k))]
  simpa only [norm_eq_weighted, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h

theorem norm_ofSmoothVector_mono {m n : ℕ} (hmn : m ≤ n) (u : SmoothVector) :
    ‖ofSmoothVector m u‖ ≤ ‖ofSmoothVector n u‖ := by
  have h := norm_le_of_multiplier (ofSmoothVector m u) (ofSmoothVector n u)
    (fun _ => 1) zero_le_one
    (fun k => by simp only [ofSmoothVector_underlying, one_smul])
    (fun k => by
      simpa only [norm_one, mul_one, one_mul] using
        sobolevWeight_mono (by exact_mod_cast hmn) k)
  simpa only [one_mul] using h

theorem sobolevWeight_add (s t : ℝ) (k : Frequency) :
    sobolevWeight (s + t) k = sobolevWeight s k * sobolevWeight t k := by
  unfold sobolevWeight
  rw [add_div, Real.rpow_add (by linarith [squaredFrequency_nonneg k])]

theorem sobolevWeight_one (k : Frequency) :
    sobolevWeight 1 k = Real.sqrt (1 + squaredFrequency k) := by
  simp only [sobolevWeight, Real.sqrt_eq_rpow, one_div]

theorem sobolevWeight_two (k : Frequency) :
    sobolevWeight 2 k = 1 + squaredFrequency k := by
  simp only [sobolevWeight, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]

theorem frequency_abs_le_weight_one (k : Frequency) (j : Fin 2) :
    |(k j : ℝ)| ≤ sobolevWeight 1 k := by
  rw [sobolevWeight_one]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (by linarith [squaredFrequency_nonneg k])]
  fin_cases j
  · change (k 0 : ℝ) ^ 2 ≤ 1 + squaredFrequency k
    rw [squaredFrequency_coordinates]
    nlinarith [sq_nonneg (k 1 : ℝ)]
  · change (k 1 : ℝ) ^ 2 ≤ 1 + squaredFrequency k
    rw [squaredFrequency_coordinates]
    nlinarith [sq_nonneg (k 0 : ℝ)]

theorem coordinateSymbol_norm_le (k : Frequency) (j : Fin 2) :
    ‖symbol k j‖ ≤ (2 * Real.pi) * sobolevWeight 1 k := by
  change ‖derivativeSymbol k j‖ ≤ _
  rw [derivativeSymbol_norm]
  exact mul_le_mul_of_nonneg_left (frequency_abs_le_weight_one k j) (by positivity)

theorem wordSymbol_norm_le (k : Frequency) (js : List (Fin 2)) :
    ‖(js.map (symbol k)).prod‖ ≤
      (2 * Real.pi) ^ js.length * sobolevWeight (js.length : ℝ) k := by
  induction js with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero,
      Nat.cast_zero, sobolevWeight, zero_div, Real.rpow_zero, mul_one, norm_one, le_refl]
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul]
    calc
      _ ≤ ((2 * Real.pi) * sobolevWeight 1 k) *
          ((2 * Real.pi) ^ js.length * sobolevWeight (js.length : ℝ) k) :=
        mul_le_mul (coordinateSymbol_norm_le k j) ih (norm_nonneg _)
          (mul_nonneg (by positivity) (sobolevWeight_pos 1 k).le)
      _ = _ := by
        rw [Nat.cast_add, Nat.cast_one, sobolevWeight_add, pow_succ]
        ring

theorem vectorDerivativeWord_fourier (u : SmoothVector) (js : List (Fin 2))
    (k : Frequency) :
    fourier (vectorL2 (vectorDerivativeWord u js)) k =
      (js.map (symbol k)).prod • fourier (vectorL2 u) k := by
  ext i
  exact vectorL2_derivativeWord_fourier u js k i

/-- Each actual coordinate derivative costs one genuine Sobolev order. -/
theorem norm_vectorDerivativeWord_le (m : ℕ) (u : SmoothVector) (js : List (Fin 2)) :
    ‖ofSmoothVector m (vectorDerivativeWord u js)‖ ≤
      (2 * Real.pi) ^ js.length * ‖ofSmoothVector (m + js.length) u‖ := by
  apply norm_le_of_multiplier _ _ (fun k => (js.map (symbol k)).prod) (by positivity)
  · exact vectorDerivativeWord_fourier u js
  · intro k
    calc
      _ ≤ sobolevWeight (m : ℝ) k *
          ((2 * Real.pi) ^ js.length * sobolevWeight (js.length : ℝ) k) :=
        mul_le_mul_of_nonneg_left (wordSymbol_norm_le k js) (sobolevWeight_pos _ _).le
      _ = _ := by rw [Nat.cast_add, sobolevWeight_add]; ring

theorem norm_coordinateDerivative_le (m : ℕ) (u : SmoothVector) (j : Fin 2) :
    ‖ofSmoothVector m (vectorDerivativeWord u [j])‖ ≤
      (2 * Real.pi) * ‖ofSmoothVector (m + 1) u‖ := by
  simpa only [List.length_singleton, pow_one] using norm_vectorDerivativeWord_le m u [j]

theorem stokesSymbol_norm (k : Frequency) :
    ‖stokesSymbol k‖ = 4 * Real.pi ^ 2 * squaredFrequency k := by
  rw [stokesSymbol_eq, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg (by positivity) (squaredFrequency_nonneg k))

/-- The actual negative Laplacian maps smooth H^(m+2) data to H^m with
the unit-period constant 4*pi^2. No equal-order boundedness is claimed. -/
theorem norm_negativeLaplacianSmooth_le (m : ℕ) (u : SmoothVector) :
    ‖ofSmoothVector m (negativeLaplacianSmooth u)‖ ≤
      (4 * Real.pi ^ 2) * ‖ofSmoothVector (m + 2) u‖ := by
  apply norm_le_of_multiplier _ _ stokesSymbol (by positivity)
  · exact negativeLaplacianSmooth_fourier u
  · intro k
    rw [stokesSymbol_norm, Nat.cast_add, Nat.cast_ofNat, sobolevWeight_add,
      sobolevWeight_two]
    have h := mul_nonneg (sobolevWeight_pos (m : ℝ) k).le
      (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
    nlinarith

/-- The same estimate for the independently defined physical planar
negative Laplacian and its actual quotient/Sobolev realization. -/
theorem norm_viscousSobolev_le (m : ℕ) (u : ℝ × ℝ → ℝ × ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    ‖ViscousProfiles.viscousSobolev m u hu hp‖ ≤
      (4 * Real.pi ^ 2) * ‖CoreTransportSobolev.planarSobolev (m + 2) u hu hp‖ := by
  rw [ViscousProfiles.viscousSobolev_eq_smooth]
  exact norm_negativeLaplacianSmooth_le m (SobolevLens.ofPeriodicPlanar u hu hp)

end FlowAnalysis.SobolevScale
