module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.VorticityFourier

@[expose] public section

/-!
# Exact curl reconstruction, including the missing velocity mean

Biot--Savart composed with curl is the full Leray projection with its zero
mode removed. Curl composed with Biot--Savart is the mean-zero part of the
first scalar component. These are identities of actual Sobolev functions.
-/

noncomputable section

namespace FlowAnalysis.VorticityHodge

open FourierLeray TorusFourier TorusSobolev SobolevScale SobolevSymbol
open TorusDerivatives TorusLaplacian PeriodicInverseLaplacian VorticityFourier

theorem biotMultiplier_divergence (k : Frequency) (v : Coefficient) :
    frequencyDivergence k (biotMultiplier k v) = 0 := by
  simp only [frequencyDivergence, Fin.sum_univ_two,
    biotMultiplier_apply_zero, biotMultiplier_apply_one, symbol]
  ring

theorem biotMultiplier_curlMultiplier (k : Frequency) (v : Coefficient) :
    biotMultiplier k (curlMultiplier k v) = if k = 0 then 0 else multiplier k v := by
  split_ifs with hk
  · subst k
    simp
  have hq : (squaredFrequency k : ℂ) ≠ 0 := by
    exact_mod_cast (squaredFrequency_pos k hk).ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) = (squaredFrequency k : ℂ) := by
    rw [squaredFrequency_coordinates]
    push_cast
    rfl
  ext i
  fin_cases i
  · change symbol k 1 * inverseSymbol k *
        (symbol k 0 * v 1 - symbol k 1 * v 0) = multiplier k v 0
    rw [multiplier_coordinate_formula]
    simp only [frequencyDivergence, Fin.sum_univ_two, inverseSymbol, stokesSymbol_eq, symbol]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    linear_combination 4 * (v 0) * hs
  · change -(symbol k 0 * inverseSymbol k *
        (symbol k 0 * v 1 - symbol k 1 * v 0)) = multiplier k v 1
    rw [multiplier_coordinate_formula]
    simp only [frequencyDivergence, Fin.sum_univ_two, inverseSymbol, stokesSymbol_eq, symbol]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    linear_combination 4 * (v 1) * hs

theorem curlMultiplier_biotMultiplier (k : Frequency) (v : Coefficient) :
    curlMultiplier k (biotMultiplier k v) = pair (if k = 0 then 0 else v 0) 0 := by
  by_cases hk : k = 0
  · subst k
    ext i
    fin_cases i <;> simp
  have hz := stokesSymbol_ne_zero k hk
  have he : symbol k 0 * -(symbol k 0 * inverseSymbol k * v 0) -
        symbol k 1 * (symbol k 1 * inverseSymbol k * v 0) = v 0 := by
    calc
      _ = stokesSymbol k * inverseSymbol k * v 0 := by unfold stokesSymbol; ring
      _ = v 0 := by rw [inverseSymbol, mul_inv_cancel₀ hz, one_mul]
  ext i
  fin_cases i
  · change symbol k 0 * -(symbol k 0 * inverseSymbol k * v 0) -
      symbol k 1 * (symbol k 1 * inverseSymbol k * v 0) = if k = 0 then 0 else v 0
    simpa only [ite_eq_right hk] using he
  · simp

/-- The coefficient operator removing exactly the zero mode. -/
def removeMeanMultiplier (k : Frequency) : Coefficient →ₗ[ℂ] Coefficient :=
  if k = 0 then 0 else LinearMap.id

theorem removeMean_estimate (s : ℝ) : Estimate s s 1 removeMeanMultiplier := by
  intro k v
  by_cases hk : k = 0
  · subst k
    change sobolevWeight s 0 * ‖(0 : Coefficient)‖ ≤
      1 * (sobolevWeight s 0 * ‖v‖)
    simp only [norm_zero, mul_zero, one_mul]
    exact mul_nonneg (sobolevWeight_pos s 0).le (norm_nonneg v)
  · simp [removeMeanMultiplier, hk]

/-- Removing the actual Haar mean, constructed spectrally. -/
def removeMean (s : ℝ) (hs : 0 ≤ s) : Sobolev s →L[ℂ] Sobolev s :=
  operator hs removeMeanMultiplier zero_le_one (removeMean_estimate s)

theorem removeMean_fourier (s : ℝ) (hs : 0 ≤ s) (u : Sobolev s) (k : Frequency) :
    fourier (removeMean s hs u).1 k = if k = 0 then 0 else fourier u.1 k := by
  rw [removeMean, operator_fourier]
  by_cases hk : k = 0 <;> simp [removeMeanMultiplier, hk]

theorem removeMean_norm_le (s : ℝ) (hs : 0 ≤ s) (u : Sobolev s) :
    ‖removeMean s hs u‖ ≤ ‖u‖ := by
  unfold removeMean
  simpa only [one_mul] using
    operator_norm_le hs removeMeanMultiplier zero_le_one (removeMean_estimate s) u

theorem removeMean_mean_zero (s : ℝ) (hs : 0 ≤ s) (u : Sobolev s) :
    mean (removeMean s hs u).1 = 0 := by
  rw [← fourier_zero_eq_mean, removeMean_fourier]
  simp

theorem removeMean_eq_self (s : ℝ) (hs : 0 ≤ s) (u : Sobolev s)
    (hu : mean u.1 = 0) : removeMean s hs u = u := by
  apply eq_of_fourier_eq
  intro k
  rw [removeMean_fourier]
  split_ifs with hk
  · subst k
    rw [fourier_zero_eq_mean, hu]
  · rfl

theorem biot_projection (s : ℝ) (hs : 0 ≤ s) (w : Sobolev s) :
    projection (s + 1) (biot s hs w) = biot s hs w := by
  apply Subtype.ext
  apply (leray_eq_self_iff _).mpr
  intro k
  rw [biot_fourier]
  exact biotMultiplier_divergence k _

/-- Full Hodge reconstruction: the zero mode is the only information lost
by the actual curl. -/
theorem biot_curl (s : ℝ) (hs : 0 ≤ s) (u : Sobolev (s + 1)) :
    biot s hs (curl s hs u) =
      removeMean (s + 1) (by linarith) (projection (s + 1) u) := by
  apply eq_of_fourier_eq
  intro k
  rw [biot_fourier, curl_fourier, biotMultiplier_curlMultiplier,
    removeMean_fourier, projection_underlying, leray_coefficient]

/-- In particular, mean-zero solenoidal velocity is recovered exactly. -/
theorem biot_curl_of_solenoidal_mean_zero (s : ℝ) (hs : 0 ≤ s)
    (u : Sobolev (s + 1)) (hdiv : projection (s + 1) u = u)
    (hmean : mean u.1 = 0) : biot s hs (curl s hs u) = u := by
  rw [biot_curl, hdiv, removeMean_eq_self (s + 1) (by linarith) u hmean]

/-- A direct Fourier statement of scalar recovery, valid for every input. -/
theorem curl_biot_fourier (s : ℝ) (hs : 0 ≤ s) (w : Sobolev s) (k : Frequency) :
    fourier (curl s hs (biot s hs w)).1 k =
      pair (if k = 0 then 0 else fourier w.1 k 0) 0 := by
  rw [curl_fourier, biot_fourier, curlMultiplier_biotMultiplier]

/-- Scalar-encoded, mean-zero vorticity is recovered as an actual function. -/
theorem curl_biot_of_scalar_mean_zero (s : ℝ) (hs : 0 ≤ s) (w : Sobolev s)
    (hscalar : ∀ k, fourier w.1 k 1 = 0) (hmean : mean w.1 = 0) :
    curl s hs (biot s hs w) = w := by
  apply eq_of_fourier_eq
  intro k
  rw [curl_biot_fourier]
  by_cases hk : k = 0
  · subst k
    rw [fourier_zero_eq_mean, hmean]
    simp [pair]
  · ext i
    fin_cases i
    · simp [hk]
    · simp [hscalar]

/-- Uniqueness of a mean-zero solenoidal velocity from its actual curl. -/
theorem eq_of_curl_eq (s : ℝ) (hs : 0 ≤ s) (u v : Sobolev (s + 1))
    (hu : projection (s + 1) u = u) (hv : projection (s + 1) v = v)
    (hmu : mean u.1 = 0) (hmv : mean v.1 = 0)
    (hc : curl s hs u = curl s hs v) : u = v := by
  rw [← biot_curl_of_solenoidal_mean_zero s hs u hu hmu,
    ← biot_curl_of_solenoidal_mean_zero s hs v hv hmv, hc]

end FlowAnalysis.VorticityHodge
