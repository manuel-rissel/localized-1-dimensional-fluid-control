module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusSobolev
public import FlowAnalysis.PeriodicSobolev

@[expose] public section

/-!
# Finite derivative energies control the actual Fourier Sobolev norm

This module proves the frequency estimate and square-summability argument
needed to pass from genuine L² derivative fields to the weighted Fourier
norm on actual torus functions.  The derivative coefficient identities are
explicit inputs to the abstract estimate; no Sobolev membership is assumed.
The normalization is the unit torus, with derivative symbol `2π i kⱼ`.
-/

noncomputable section

namespace FlowAnalysis.FourierSobolevEnergy

open FourierLeray TorusFourier TorusSobolev
open scoped ENNReal Topology

/-- An elementary, deliberately nonoptimal estimate using only the two pure
derivatives of order `m` and the zeroth derivative. -/
theorem one_add_add_pow_le (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + a + b) ^ m ≤ 3 ^ m * (1 + a ^ m + b ^ m) := by
  let M := max 1 (max a b)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have h1 : 1 ≤ M := le_max_left _ _
  have haM : a ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbM : b ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp : M ^ m ≤ 1 + a ^ m + b ^ m := by
    rcases le_total (max a b) 1 with h | h
    · rw [show M = 1 by exact max_eq_left h, one_pow]
      linarith [pow_nonneg ha m, pow_nonneg hb m]
    · rw [show M = max a b by exact max_eq_right h]
      rcases le_total b a with hab | hab
      · rw [max_eq_left hab]
        linarith [pow_nonneg hb m]
      · rw [max_eq_right hab]
        linarith [pow_nonneg ha m]
  calc
    (1 + a + b) ^ m ≤ (3 * M) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    _ = 3 ^ m * M ^ m := mul_pow _ _ _
    _ ≤ 3 ^ m * (1 + a ^ m + b ^ m) :=
      mul_le_mul_of_nonneg_left hp (by positivity)

theorem sobolevWeight_nat_sq (m : ℕ) (k : Frequency) :
    sobolevWeight (m : ℝ) k ^ 2 = (1 + squaredFrequency k) ^ m := by
  have hbase : 0 ≤ 1 + squaredFrequency k := by
    rw [squaredFrequency_coordinates]
    positivity
  unfold sobolevWeight
  rw [← Real.rpow_mul_natCast hbase]
  norm_num only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_natCast]

theorem frequency_weight_bound (m : ℕ) (k : Frequency) :
    sobolevWeight (m : ℝ) k ^ 2 ≤
      3 ^ m * (1 + ((k 0 : ℝ) ^ 2) ^ m + ((k 1 : ℝ) ^ 2) ^ m) := by
  rw [sobolevWeight_nat_sq, squaredFrequency_coordinates]
  simpa only [add_assoc] using one_add_add_pow_le m (sq_nonneg (k 0 : ℝ))
    (sq_nonneg (k 1 : ℝ))

/-- The physical derivative multiplier for the normalized unit torus. -/
def derivativeSymbol (k : Frequency) (j : Fin 2) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)

theorem derivativeSymbol_norm (k : Frequency) (j : Fin 2) :
    ‖derivativeSymbol k j‖ = 2 * Real.pi * |(k j : ℝ)| := by
  simp [derivativeSymbol, Complex.norm_intCast, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]

theorem frequency_le_derivativeSymbol_norm (k : Frequency) (j : Fin 2) :
    |(k j : ℝ)| ≤ ‖derivativeSymbol k j‖ := by
  rw [derivativeSymbol_norm]
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact le_mul_of_one_le_left (abs_nonneg _) hpi

theorem frequency_power_le_symbol (m : ℕ) (k : Frequency) (j : Fin 2) :
    ((k j : ℝ) ^ 2) ^ m ≤ ‖derivativeSymbol k j ^ m‖ ^ 2 := by
  rw [norm_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (frequency_le_derivativeSymbol_norm k j) m
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |(k j : ℝ)| ^ m) h 2
  calc
    ((k j : ℝ) ^ 2) ^ m = (|(k j : ℝ)| ^ m) ^ 2 := by
      rw [← sq_abs (k j : ℝ), ← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
    _ ≤ (‖derivativeSymbol k j‖ ^ m) ^ 2 := hh

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The estimate holds in any complex normed coefficient space, so it applies
equally to scalar, vector, and tensor coefficients. -/
theorem weighted_norm_sq_le (m : ℕ) (k : Frequency) (z : E) :
    ‖(sobolevWeight (m : ℝ) k : ℂ) • z‖ ^ 2 ≤
      3 ^ m * (‖z‖ ^ 2 + ‖derivativeSymbol k 0 ^ m • z‖ ^ 2 +
        ‖derivativeSymbol k 1 ^ m • z‖ ^ 2) := by
  have hj (j : Fin 2) : ((k j : ℝ) ^ 2) ^ m * ‖z‖ ^ 2 ≤
      ‖derivativeSymbol k j ^ m • z‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (frequency_power_le_symbol m k j) (sq_nonneg _)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevWeight_pos _ _), mul_pow]
  calc
    _ ≤ (3 ^ m * (1 + ((k 0 : ℝ) ^ 2) ^ m + ((k 1 : ℝ) ^ 2) ^ m)) *
        ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (frequency_weight_bound m k) (sq_nonneg _)
    _ = 3 ^ m * (‖z‖ ^ 2 + ((k 0 : ℝ) ^ 2) ^ m * ‖z‖ ^ 2 +
        ((k 1 : ℝ) ^ 2) ^ m * ‖z‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (hj 0)) (hj 1)) (by positivity)

/-- Actual square summability follows from square summability of the given
zeroth and two pure derivative fields. -/
theorem weighted_square_summable (m : ℕ)
    (u d₀ d₁ : lp (fun _ : Frequency => E) 2)
    (h₀ : ∀ k, d₀ k = derivativeSymbol k 0 ^ m • u k)
    (h₁ : ∀ k, d₁ k = derivativeSymbol k 1 ^ m • u k) :
    Summable (fun k => ‖(sobolevWeight (m : ℝ) k : ℂ) • u k‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun k => ?_)
    ((((FourierTranspose.square_summable u).add (FourierTranspose.square_summable d₀)).add
      (FourierTranspose.square_summable d₁)).mul_left (3 ^ m))
  simpa only [h₀, h₁] using weighted_norm_sq_le m k (u k)

theorem weighted_memℓp (m : ℕ)
    (u d₀ d₁ : lp (fun _ : Frequency => E) 2)
    (h₀ : ∀ k, d₀ k = derivativeSymbol k 0 ^ m • u k)
    (h₁ : ∀ k, d₁ k = derivativeSymbol k 1 ^ m • u k) :
    Memℓp (fun k => (sobolevWeight (m : ℝ) k : ℂ) • u k) (2 : ENNReal) := by
  apply memℓp_gen
  simpa using weighted_square_summable m u d₀ d₁ h₀ h₁

theorem weighted_sum_le (m : ℕ)
    (u d₀ d₁ : lp (fun _ : Frequency => E) 2)
    (h₀ : ∀ k, d₀ k = derivativeSymbol k 0 ^ m • u k)
    (h₁ : ∀ k, d₁ k = derivativeSymbol k 1 ^ m • u k) :
    (∑' k, ‖(sobolevWeight (m : ℝ) k : ℂ) • u k‖ ^ 2) ≤
      3 ^ m * (‖u‖ ^ 2 + ‖d₀‖ ^ 2 + ‖d₁‖ ^ 2) := by
  have hu := FourierTranspose.square_summable u
  have hzero := FourierTranspose.square_summable d₀
  have hone := FourierTranspose.square_summable d₁
  calc
    _ ≤ ∑' k, 3 ^ m * (‖u k‖ ^ 2 + ‖d₀ k‖ ^ 2 + ‖d₁ k‖ ^ 2) := by
      apply Summable.tsum_le_tsum
        (fun k => by simpa only [h₀, h₁] using weighted_norm_sq_le m k (u k))
        (weighted_square_summable m u d₀ d₁ h₀ h₁)
        (((hu.add hzero).add hone).mul_left (3 ^ m))
    _ = _ := by
      rw [tsum_mul_left, (hu.add hzero).tsum_add hone, hu.tsum_add hzero,
        ← FourierTranspose.norm_sq_eq_tsum, ← FourierTranspose.norm_sq_eq_tsum,
        ← FourierTranspose.norm_sq_eq_tsum]

end Coefficients

/-- A membership theorem about actual torus L² functions.  Its hypotheses
specify actual L² derivative fields through their integral coefficients. -/
theorem hasOrder_of_pure_derivatives (m : ℕ) (u d₀ d₁ : TorusL2)
    (h₀ : ∀ k, fourier d₀ k = derivativeSymbol k 0 ^ m • fourier u k)
    (h₁ : ∀ k, fourier d₁ k = derivativeSymbol k 1 ^ m • fourier u k) :
    HasOrder (m : ℝ) u :=
  weighted_memℓp m (fourier u) (fourier d₀) (fourier d₁) h₀ h₁

/-- The Sobolev element is constructed from the derivative data. -/
def ofPureDerivatives (m : ℕ) (u d₀ d₁ : TorusL2)
    (h₀ : ∀ k, fourier d₀ k = derivativeSymbol k 0 ^ m • fourier u k)
    (h₁ : ∀ k, fourier d₁ k = derivativeSymbol k 1 ^ m • fourier u k) :
    Sobolev (m : ℝ) :=
  ⟨u, hasOrder_of_pure_derivatives m u d₀ d₁ h₀ h₁⟩

@[simp] theorem ofPureDerivatives_underlying (m : ℕ) (u d₀ d₁ : TorusL2)
    (h₀ : ∀ k, fourier d₀ k = derivativeSymbol k 0 ^ m • fourier u k)
    (h₁ : ∀ k, fourier d₁ k = derivativeSymbol k 1 ^ m • fourier u k) :
    (ofPureDerivatives m u d₀ d₁ h₀ h₁).1 = u := rfl

theorem norm_sq_le_pure_derivatives (m : ℕ) (u d₀ d₁ : TorusL2)
    (h₀ : ∀ k, fourier d₀ k = derivativeSymbol k 0 ^ m • fourier u k)
    (h₁ : ∀ k, fourier d₁ k = derivativeSymbol k 1 ^ m • fourier u k) :
    ‖ofPureDerivatives m u d₀ d₁ h₀ h₁‖ ^ 2 ≤
      3 ^ m * (‖u‖ ^ 2 + ‖d₀‖ ^ 2 + ‖d₁‖ ^ 2) := by
  rw [norm_sq_eq_weighted_sum]
  simpa only [ofPureDerivatives_underlying, LinearIsometryEquiv.norm_map] using
    weighted_sum_le m (fourier u) (fourier d₀) (fourier d₁) h₀ h₁

/-- The same estimate for any existing Sobolev element, independently of the
proof used to construct its membership. -/
theorem norm_sq_le (m : ℕ) (u : Sobolev (m : ℝ)) (d₀ d₁ : TorusL2)
    (h₀ : ∀ k, fourier d₀ k = derivativeSymbol k 0 ^ m • fourier u.1 k)
    (h₁ : ∀ k, fourier d₁ k = derivativeSymbol k 1 ^ m • fourier u.1 k) :
    ‖u‖ ^ 2 ≤ 3 ^ m * (‖u.1‖ ^ 2 + ‖d₀‖ ^ 2 + ‖d₁‖ ^ 2) := by
  rw [norm_sq_eq_weighted_sum]
  simpa only [LinearIsometryEquiv.norm_map] using
    weighted_sum_le m (fourier u.1) (fourier d₀) (fourier d₁) h₀ h₁

/-- Vanishing of the three actual derivative L² energies implies convergence
in the actual Fourier Sobolev norm, for arbitrary parameter filters. -/
theorem tendsto_zero_of_pure_derivative_energy (m : ℕ) {ι : Type*} {l : Filter ι}
    (u : ι → Sobolev (m : ℝ)) (d₀ d₁ : ι → TorusL2)
    (h₀ : ∀ i k, fourier (d₀ i) k = derivativeSymbol k 0 ^ m • fourier (u i).1 k)
    (h₁ : ∀ i k, fourier (d₁ i) k = derivativeSymbol k 1 ^ m • fourier (u i).1 k)
    (henergy : Filter.Tendsto
      (fun i => ‖(u i).1‖ ^ 2 + ‖d₀ i‖ ^ 2 + ‖d₁ i‖ ^ 2) l (𝓝 0)) :
    Filter.Tendsto u l (𝓝 0) := by
  apply squeeze_zero_norm (fun i => Real.le_sqrt_of_sq_le
    (norm_sq_le m (u i) (d₀ i) (d₁ i) (h₀ i) (h₁ i)))
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
    (show Filter.Tendsto
      (fun i => 3 ^ m * (‖(u i).1‖ ^ 2 + ‖d₀ i‖ ^ 2 + ‖d₁ i‖ ^ 2)) l (𝓝 0) by
        simpa using henergy.const_mul (3 ^ m))

open PeriodicSobolev

def zeroIndex (m : ℕ) : MultiIndex m :=
  ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩

def firstIndex (m : ℕ) : MultiIndex m :=
  ⟨(⟨m, by omega⟩, ⟨0, by omega⟩), by simp⟩

def secondIndex (m : ℕ) : MultiIndex m :=
  ⟨(⟨0, by omega⟩, ⟨m, by omega⟩), by simp⟩

def multiSymbol (m : ℕ) (k : Frequency) (a : MultiIndex m) : ℂ :=
  derivativeSymbol k 0 ^ a.val.1.val * derivativeSymbol k 1 ^ a.val.2.val

@[simp] theorem multiSymbol_zero (m : ℕ) (k : Frequency) :
    multiSymbol m k (zeroIndex m) = 1 := by simp [multiSymbol, zeroIndex]

@[simp] theorem multiSymbol_first (m : ℕ) (k : Frequency) :
    multiSymbol m k (firstIndex m) = derivativeSymbol k 0 ^ m := by
  simp [multiSymbol, firstIndex]

@[simp] theorem multiSymbol_second (m : ℕ) (k : Frequency) :
    multiSymbol m k (secondIndex m) = derivativeSymbol k 1 ^ m := by
  simp [multiSymbol, secondIndex]

/-- The finite energy of actual L² derivative fields.  The index set is exactly
the multiindices of total order at most `m` used by `PeriodicSobolev`. -/
def derivativeEnergy (m : ℕ) (D : MultiIndex m → TorusL2) : ℝ :=
  ∑ a, ‖D a‖ ^ 2

theorem derivativeEnergy_nonneg (m : ℕ) (D : MultiIndex m → TorusL2) :
    0 ≤ derivativeEnergy m D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_sq_le_derivativeEnergy (m : ℕ) (D : MultiIndex m → TorusL2)
    (a : MultiIndex m) : ‖D a‖ ^ 2 ≤ derivativeEnergy m D := by
  unfold derivativeEnergy
  exact Finset.single_le_sum (f := fun b : MultiIndex m => ‖D b‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem hasOrder_of_derivative_family (m : ℕ) (D : MultiIndex m → TorusL2)
    (hcoeff : ∀ a k, fourier (D a) k =
      multiSymbol m k a • fourier (D (zeroIndex m)) k) :
    HasOrder (m : ℝ) (D (zeroIndex m)) := by
  apply hasOrder_of_pure_derivatives m _ (D (firstIndex m)) (D (secondIndex m))
  · intro k
    simpa only [multiSymbol_first] using hcoeff (firstIndex m) k
  · intro k
    simpa only [multiSymbol_second] using hcoeff (secondIndex m) k

def ofDerivativeFamily (m : ℕ) (D : MultiIndex m → TorusL2)
    (hcoeff : ∀ a k, fourier (D a) k =
      multiSymbol m k a • fourier (D (zeroIndex m)) k) : Sobolev (m : ℝ) :=
  ⟨D (zeroIndex m), hasOrder_of_derivative_family m D hcoeff⟩

@[simp] theorem ofDerivativeFamily_underlying (m : ℕ) (D : MultiIndex m → TorusL2)
    (hcoeff : ∀ a k, fourier (D a) k =
      multiSymbol m k a • fourier (D (zeroIndex m)) k) :
    (ofDerivativeFamily m D hcoeff).1 = D (zeroIndex m) := rfl

/-- A convenient full multiindex bound.  The extra factor three also handles
`m = 0`, when all three selected derivative indices coincide. -/
theorem norm_sq_le_derivative_family (m : ℕ) (D : MultiIndex m → TorusL2)
    (hcoeff : ∀ a k, fourier (D a) k =
      multiSymbol m k a • fourier (D (zeroIndex m)) k) :
    ‖ofDerivativeFamily m D hcoeff‖ ^ 2 ≤ 3 ^ (m + 1) * derivativeEnergy m D := by
  have h := norm_sq_le m (ofDerivativeFamily m D hcoeff)
    (D (firstIndex m)) (D (secondIndex m))
    (fun k => by simpa only [ofDerivativeFamily_underlying, multiSymbol_first] using hcoeff (firstIndex m) k)
    (fun k => by simpa only [ofDerivativeFamily_underlying, multiSymbol_second] using hcoeff (secondIndex m) k)
  calc
    _ ≤ 3 ^ m * (‖D (zeroIndex m)‖ ^ 2 + ‖D (firstIndex m)‖ ^ 2 +
        ‖D (secondIndex m)‖ ^ 2) := h
    _ ≤ 3 ^ m * (3 * derivativeEnergy m D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [norm_sq_le_derivativeEnergy m D (zeroIndex m),
        norm_sq_le_derivativeEnergy m D (firstIndex m),
        norm_sq_le_derivativeEnergy m D (secondIndex m)]
    _ = _ := by rw [pow_succ]; ring

theorem tendsto_zero_of_derivative_family_energy (m : ℕ) {ι : Type*} {l : Filter ι}
    (D : ι → MultiIndex m → TorusL2)
    (hcoeff : ∀ i a k, fourier (D i a) k =
      multiSymbol m k a • fourier (D i (zeroIndex m)) k)
    (henergy : Filter.Tendsto (fun i => derivativeEnergy m (D i)) l (𝓝 0)) :
    Filter.Tendsto (fun i => ofDerivativeFamily m (D i) (hcoeff i)) l (𝓝 0) := by
  apply squeeze_zero_norm (fun i => Real.le_sqrt_of_sq_le
    (norm_sq_le_derivative_family m (D i) (hcoeff i)))
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
    (show Filter.Tendsto (fun i => 3 ^ (m + 1) * derivativeEnergy m (D i)) l (𝓝 0) by
      simpa using henergy.const_mul (3 ^ (m + 1)))

end FlowAnalysis.FourierSobolevEnergy
