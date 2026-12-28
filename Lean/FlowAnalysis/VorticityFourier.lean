module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevSymbol
public import FlowAnalysis.PeriodicInverseLaplacian

@[expose] public section

/-!
# Curl and Biot--Savart on the actual Sobolev scale

A scalar vorticity is stored in the first component of an actual vector L²
field; the second component is ignored by the Biot--Savart map and is zero
in every curl output. This explicit encoding reuses the established torus
function spaces without introducing a sequence-only replacement.

The Biot--Savart symbol is `(∂₂,-∂₁)(-Δ)⁻¹`. It gains one full Sobolev order;
curl loses exactly one order. Zero frequency is treated separately, because
vorticity does not determine the velocity mean.
-/

noncomputable section

namespace FlowAnalysis.VorticityFourier

open FourierLeray TorusFourier TorusSobolev SobolevScale SobolevSymbol
open TorusDerivatives TorusLaplacian PeriodicInverseLaplacian

/-- A literal two-component complex Euclidean vector. -/
def pair (a b : ℂ) : Coefficient := WithLp.toLp 2 ![a, b]

@[simp] theorem pair_zero (a b : ℂ) : pair a b 0 = a := rfl
@[simp] theorem pair_one (a b : ℂ) : pair a b 1 = b := rfl

theorem pair_norm_sq (a b : ℂ) : ‖pair a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [pair, Fin.sum_univ_two]

theorem pair_norm_le (a b : ℂ) : ‖pair a b‖ ≤ ‖a‖ + ‖b‖ := by
  have h := pair_norm_sq a b
  nlinarith [norm_nonneg (pair a b), norm_nonneg a, norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b)]

theorem pair_zero_norm (a : ℂ) : ‖pair a 0‖ = ‖a‖ := by
  have h := pair_norm_sq a 0
  simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The actual unit-period curl symbol, encoded as `(curl,0)`. -/
def curlMultiplier (k : Frequency) : Coefficient →ₗ[ℂ] Coefficient where
  toFun v := pair (symbol k 0 * v 1 - symbol k 1 * v 0) 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp [pair, mul_add, sub_add_sub_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [pair, smul_eq_mul]
    ring

/-- The inverse curl on mean-zero scalar vorticity. -/
def biotMultiplier (k : Frequency) : Coefficient →ₗ[ℂ] Coefficient where
  toFun v := pair (symbol k 1 * inverseSymbol k * v 0)
    (-(symbol k 0 * inverseSymbol k * v 0))
  map_add' u v := by
    ext i
    fin_cases i <;> simp [pair, mul_add, neg_add_rev, add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [pair, smul_eq_mul] <;> ring

@[simp] theorem curlMultiplier_apply_zero (k : Frequency) (v : Coefficient) :
    curlMultiplier k v 0 = symbol k 0 * v 1 - symbol k 1 * v 0 := rfl

@[simp] theorem curlMultiplier_apply_one (k : Frequency) (v : Coefficient) :
    curlMultiplier k v 1 = 0 := rfl

@[simp] theorem biotMultiplier_apply_zero (k : Frequency) (v : Coefficient) :
    biotMultiplier k v 0 = symbol k 1 * inverseSymbol k * v 0 := rfl

@[simp] theorem biotMultiplier_apply_one (k : Frequency) (v : Coefficient) :
    biotMultiplier k v 1 = -(symbol k 0 * inverseSymbol k * v 0) := rfl

@[simp] theorem curlMultiplier_zero_frequency (v : Coefficient) :
    curlMultiplier 0 v = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem biotMultiplier_zero_frequency (v : Coefficient) :
    biotMultiplier 0 v = 0 := by ext i; fin_cases i <;> simp

theorem curlMultiplier_norm_le (k : Frequency) (v : Coefficient) :
    ‖curlMultiplier k v‖ ≤ (4 * Real.pi) * (sobolevWeight 1 k * ‖v‖) := by
  change ‖pair (symbol k 0 * v 1 - symbol k 1 * v 0) 0‖ ≤ _
  rw [pair_zero_norm]
  calc
    _ ≤ ‖symbol k 0‖ * ‖v 1‖ + ‖symbol k 1‖ * ‖v 0‖ := by
      simpa only [norm_mul] using norm_sub_le (symbol k 0 * v 1) (symbol k 1 * v 0)
    _ ≤ ((2 * Real.pi) * sobolevWeight 1 k) * ‖v‖ +
        ((2 * Real.pi) * sobolevWeight 1 k) * ‖v‖ := by
      apply add_le_add
      · exact mul_le_mul (coordinateSymbol_norm_le k 0) (PiLp.norm_apply_le v 1)
          (norm_nonneg _) (mul_nonneg (by positivity) (sobolevWeight_pos 1 k).le)
      · exact mul_le_mul (coordinateSymbol_norm_le k 1) (PiLp.norm_apply_le v 0)
          (norm_nonneg _) (mul_nonneg (by positivity) (sobolevWeight_pos 1 k).le)
    _ = _ := by ring

/-- The integer frequency gap pays for the inverse derivative, including the
correct unit-period factor `2*pi`. The zero coefficient is harmless. -/
theorem weighted_inverse_derivative_le (k : Frequency) (j : Fin 2) :
    sobolevWeight 1 k * ‖symbol k j * inverseSymbol k‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp
  have hq := squaredFrequency_ge_one k hk
  have hqp := squaredFrequency_pos k hk
  have hp := Real.pi_gt_three
  have hw := sobolevWeight_pos 1 k
  have hw2 : (sobolevWeight 1 k) ^ 2 = 1 + squaredFrequency k := by
    rw [sobolevWeight_one, Real.sq_sqrt (by linarith [squaredFrequency_nonneg k])]
  have hj := frequency_abs_le_weight_one k j
  have hprod : sobolevWeight 1 k * |(k j : ℝ)| ≤ 2 * squaredFrequency k := by
    nlinarith [mul_le_mul_of_nonneg_left hj hw.le]
  change sobolevWeight 1 k * ‖FourierSobolevEnergy.derivativeSymbol k j * inverseSymbol k‖ ≤ _
  rw [norm_mul, FourierSobolevEnergy.derivativeSymbol_norm,
    inverseSymbol_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * Real.pi ^ 2 * squaredFrequency k))]
  rw [← div_eq_mul_inv, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < 4 * Real.pi ^ 2 * squaredFrequency k)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * Real.pi by positivity),
    mul_nonneg (mul_nonneg (show 0 ≤ 4 * Real.pi by positivity) (show 0 ≤ Real.pi - 1 by linarith)) hqp.le]

theorem biotMultiplier_weighted_norm_le (k : Frequency) (v : Coefficient) :
    sobolevWeight 1 k * ‖biotMultiplier k v‖ ≤ 2 * ‖v‖ := by
  change sobolevWeight 1 k *
    ‖pair (symbol k 1 * inverseSymbol k * v 0)
      (-(symbol k 0 * inverseSymbol k * v 0))‖ ≤ _
  calc
    _ ≤ sobolevWeight 1 k *
        (‖symbol k 1 * inverseSymbol k * v 0‖ +
          ‖-(symbol k 0 * inverseSymbol k * v 0)‖) :=
      mul_le_mul_of_nonneg_left (pair_norm_le _ _) (sobolevWeight_pos _ _).le
    _ = (sobolevWeight 1 k * ‖symbol k 1 * inverseSymbol k‖) * ‖v 0‖ +
        (sobolevWeight 1 k * ‖symbol k 0 * inverseSymbol k‖) * ‖v 0‖ := by
      simp only [norm_neg, norm_mul]
      ring
    _ ≤ 1 * ‖v‖ + 1 * ‖v‖ :=
      add_le_add (mul_le_mul (weighted_inverse_derivative_le k 1)
        (PiLp.norm_apply_le v 0) (norm_nonneg _) zero_le_one)
        (mul_le_mul (weighted_inverse_derivative_le k 0)
          (PiLp.norm_apply_le v 0) (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem curl_estimate (s : ℝ) : Estimate (s + 1) s (4 * Real.pi) curlMultiplier := by
  intro k v
  rw [sobolevWeight_add]
  have h := mul_le_mul_of_nonneg_left (curlMultiplier_norm_le k v)
    (sobolevWeight_pos s k).le
  nlinarith

theorem biot_estimate (s : ℝ) : Estimate s (s + 1) 2 biotMultiplier := by
  intro k v
  rw [sobolevWeight_add]
  have h := mul_le_mul_of_nonneg_left (biotMultiplier_weighted_norm_le k v)
    (sobolevWeight_pos s k).le
  nlinarith

/-- Curl loses one order on genuine Sobolev functions. -/
def curl (s : ℝ) (hs : 0 ≤ s) : Sobolev (s + 1) →L[ℂ] Sobolev s :=
  operator hs curlMultiplier (by positivity) (curl_estimate s)

/-- Biot--Savart gains one order on genuine Sobolev functions. -/
def biot (s : ℝ) (hs : 0 ≤ s) : Sobolev s →L[ℂ] Sobolev (s + 1) :=
  operator (by linarith : 0 ≤ s + 1) biotMultiplier (by norm_num) (biot_estimate s)

theorem curl_fourier (s : ℝ) (hs : 0 ≤ s) (u : Sobolev (s + 1)) (k : Frequency) :
    fourier (curl s hs u).1 k = curlMultiplier k (fourier u.1 k) :=
  operator_fourier hs curlMultiplier (by positivity) (curl_estimate s) u k

theorem biot_fourier (s : ℝ) (hs : 0 ≤ s) (w : Sobolev s) (k : Frequency) :
    fourier (biot s hs w).1 k = biotMultiplier k (fourier w.1 k) :=
  operator_fourier (by linarith : 0 ≤ s + 1) biotMultiplier (by norm_num) (biot_estimate s) w k

theorem curl_norm_le (s : ℝ) (hs : 0 ≤ s) (u : Sobolev (s + 1)) :
    ‖curl s hs u‖ ≤ (4 * Real.pi) * ‖u‖ :=
  operator_norm_le hs curlMultiplier (by positivity) (curl_estimate s) u

theorem biot_norm_le (s : ℝ) (hs : 0 ≤ s) (w : Sobolev s) :
    ‖biot s hs w‖ ≤ 2 * ‖w‖ :=
  operator_norm_le (by linarith : 0 ≤ s + 1) biotMultiplier (by norm_num) (biot_estimate s) w

theorem curl_mean_zero (s : ℝ) (hs : 0 ≤ s) (u : Sobolev (s + 1)) :
    mean (curl s hs u).1 = 0 := by
  rw [← fourier_zero_eq_mean, curl_fourier, curlMultiplier_zero_frequency]

theorem biot_mean_zero (s : ℝ) (hs : 0 ≤ s) (w : Sobolev s) :
    mean (biot s hs w).1 = 0 := by
  rw [← fourier_zero_eq_mean, biot_fourier, biotMultiplier_zero_frequency]

end FlowAnalysis.VorticityFourier
