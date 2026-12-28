module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevScale

@[expose] public section

/-!
# Reverse physical derivative-energy estimates

The actual finite family of coordinate derivatives through order m is
bounded by the genuine Fourier H^m norm, with an explicit finite constant.
Together with SmoothSobolev this gives both directions of the comparison
with physical derivative energies. Differences are covered directly, and
the existing quotient-to-cell identities turn the estimate into an actual
Lebesgue integral statement. Constant-direction derivatives are also
estimated with their required loss of one Sobolev order.
-/

noncomputable section

namespace FlowAnalysis.SobolevDerivativeBounds

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open TorusDerivatives TorusSolenoidal SobolevScale FourierSobolevEnergy PeriodicSobolev

theorem norm_ofSmoothVector_sub_mono {m n : ℕ} (hmn : m ≤ n) (u v : SmoothVector) :
    ‖ofSmoothVector m u - ofSmoothVector m v‖ ≤
      ‖ofSmoothVector n u - ofSmoothVector n v‖ := by
  have h := norm_le_of_multiplier
    (ofSmoothVector m u - ofSmoothVector m v)
    (ofSmoothVector n u - ofSmoothVector n v) (fun _ => 1) zero_le_one
    (fun k => by
      change fourier (vectorL2 u - vectorL2 v) k = 1 • fourier (vectorL2 u - vectorL2 v) k
      rw [one_smul])
    (fun k => by
      simpa only [norm_one, mul_one, one_mul] using
        sobolevWeight_mono (by exact_mod_cast hmn) k)
  simpa only [one_mul] using h

theorem norm_vectorDerivativeWord_sub_le (m : ℕ) (u v : SmoothVector)
    (js : List (Fin 2)) :
    ‖ofSmoothVector m (vectorDerivativeWord u js) -
      ofSmoothVector m (vectorDerivativeWord v js)‖ ≤
      (2 * Real.pi) ^ js.length *
        ‖ofSmoothVector (m + js.length) u - ofSmoothVector (m + js.length) v‖ := by
  apply norm_le_of_multiplier _ _ (fun k => (js.map (symbol k)).prod) (by positivity)
  · intro k
    change fourier (vectorL2 (vectorDerivativeWord u js) -
      vectorL2 (vectorDerivativeWord v js)) k =
      (js.map (symbol k)).prod • fourier (vectorL2 u - vectorL2 v) k
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply,
      vectorDerivativeWord_fourier, smul_sub]
  · intro k
    calc
      _ ≤ sobolevWeight (m : ℝ) k *
          ((2 * Real.pi) ^ js.length * sobolevWeight (js.length : ℝ) k) :=
        mul_le_mul_of_nonneg_left (wordSymbol_norm_le k js) (sobolevWeight_pos _ _).le
      _ = _ := by rw [Nat.cast_add, sobolevWeight_add]; ring

theorem normL2_le_of_multiplier {t C : ℝ} (v : TorusL2) (u : Sobolev t)
    (q : Frequency → ℂ) (hC : 0 ≤ C)
    (hcoeff : ∀ k, fourier v k = q k • fourier u.1 k)
    (hbound : ∀ k, ‖q k‖ ≤ C * sobolevWeight t k) :
    ‖v‖ ≤ C * ‖u‖ := by
  have h : ‖fourier v‖ ≤ ‖C • weighted t u‖ := by
    apply fourierL2_norm_le
    intro k
    rw [hcoeff k]
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hC, weighted_apply]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos t k)]
    nlinarith [mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg (fourier u.1 k))]
  simpa only [norm_eq_weighted, fourier.norm_map, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hC] using h

theorem wordSymbol_norm_le_order {m : ℕ} (k : Frequency) (js : List (Fin 2))
    (hlen : js.length ≤ m) :
    ‖(js.map (symbol k)).prod‖ ≤ (2 * Real.pi) ^ m * sobolevWeight (m : ℝ) k := by
  exact (wordSymbol_norm_le k js).trans (mul_le_mul
    (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) hlen)
    (sobolevWeight_mono (by exact_mod_cast hlen) k)
    (sobolevWeight_pos _ _).le (by positivity))

theorem norm_vectorDerivativeWord_L2_le {m : ℕ} (u : SmoothVector)
    (js : List (Fin 2)) (hlen : js.length ≤ m) :
    ‖vectorL2 (vectorDerivativeWord u js)‖ ≤
      (2 * Real.pi) ^ m * ‖ofSmoothVector m u‖ :=
  normL2_le_of_multiplier _ _ (fun k => (js.map (symbol k)).prod) (by positivity)
    (vectorDerivativeWord_fourier u js) (fun k => wordSymbol_norm_le_order k js hlen)

theorem norm_vectorDerivativeWord_sub_L2_le {m : ℕ} (u v : SmoothVector)
    (js : List (Fin 2)) (hlen : js.length ≤ m) :
    ‖vectorL2 (vectorDerivativeWord u js) - vectorL2 (vectorDerivativeWord v js)‖ ≤
      (2 * Real.pi) ^ m * ‖ofSmoothVector m u - ofSmoothVector m v‖ := by
  apply normL2_le_of_multiplier _ _ (fun k => (js.map (symbol k)).prod) (by positivity)
  · intro k
    change fourier (vectorL2 (vectorDerivativeWord u js) -
      vectorL2 (vectorDerivativeWord v js)) k =
      (js.map (symbol k)).prod • fourier (vectorL2 u - vectorL2 v) k
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply,
      vectorDerivativeWord_fourier, smul_sub]
  · exact fun k => wordSymbol_norm_le_order k js hlen

theorem coordinateIndices_length_le (m : ℕ) (a : MultiIndex m) :
    (coordinateIndices m a).length ≤ m := by
  simpa only [coordinateIndices, List.length_append, List.length_replicate] using a.property

def derivativeEnergyConstant (m : ℕ) : ℝ :=
  (Fintype.card (MultiIndex m) : ℝ) * (2 * Real.pi) ^ (2 * m)

theorem derivativeEnergyConstant_nonneg (m : ℕ) : 0 ≤ derivativeEnergyConstant m := by
  unfold derivativeEnergyConstant
  positivity

theorem derivativeField_norm_le (m : ℕ) (u : SmoothVector) (a : MultiIndex m) :
    ‖derivativeField m u a‖ ≤ (2 * Real.pi) ^ m * ‖ofSmoothVector m u‖ :=
  norm_vectorDerivativeWord_L2_le u (coordinateIndices m a) (coordinateIndices_length_le m a)

theorem derivativeField_sub_norm_le (m : ℕ) (u v : SmoothVector) (a : MultiIndex m) :
    ‖derivativeField m u a - derivativeField m v a‖ ≤
      (2 * Real.pi) ^ m * ‖ofSmoothVector m u - ofSmoothVector m v‖ :=
  norm_vectorDerivativeWord_sub_L2_le u v (coordinateIndices m a) (coordinateIndices_length_le m a)

/-- Reverse control of the actual finite coordinate-derivative energy. -/
theorem derivative_energy_le_norm_sq (m : ℕ) (u : SmoothVector) :
    derivativeEnergy m (derivativeField m u) ≤
      derivativeEnergyConstant m * ‖ofSmoothVector m u‖ ^ 2 := by
  unfold derivativeEnergy
  calc
    _ ≤ ∑ _a : MultiIndex m, ((2 * Real.pi) ^ m * ‖ofSmoothVector m u‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (derivativeField_norm_le m u a)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
        derivativeEnergyConstant, ← pow_mul, Nat.mul_comm m 2]
      ring

theorem derivative_energy_sub_le_norm_sq (m : ℕ) (u v : SmoothVector) :
    derivativeEnergy m (fun a => derivativeField m u a - derivativeField m v a) ≤
      derivativeEnergyConstant m * ‖ofSmoothVector m u - ofSmoothVector m v‖ ^ 2 := by
  unfold derivativeEnergy
  calc
    _ ≤ ∑ _a : MultiIndex m,
        ((2 * Real.pi) ^ m * ‖ofSmoothVector m u - ofSmoothVector m v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (derivativeField_sub_norm_le m u v a)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
        derivativeEnergyConstant, ← pow_mul, Nat.mul_comm m 2]
      ring

/-- Reverse control of the genuine physical derivative integrals over the
unit square, using the proved quotient-to-cell identification. -/
theorem cell_energy_le_norm_sq (m : ℕ) (u v : SmoothVector) :
    cellDerivativeEnergy m u v ≤
      derivativeEnergyConstant m * ‖ofSmoothVector m u - ofSmoothVector m v‖ ^ 2 := by
  rw [← derivative_energy_eq_cell]
  exact derivative_energy_sub_le_norm_sq m u v

theorem real_derivative_energy_le_norm_sq (m : ℕ) (f g : Fin 2 → (ℝ × ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (hpf : ∀ i p n, f i (p + Periodization.shift 1 n) = f i p)
    (hpg : ∀ i p n, g i (p + Periodization.shift 1 n) = g i p) :
    (∑ i : Fin 2, sobolevDerivativeEnergy m 1 (f i) (g i)) ≤
      derivativeEnergyConstant m *
        ‖ofSmoothVector m (ofRealPeriodicVector f hf hpf) -
          ofSmoothVector m (ofRealPeriodicVector g hg hpg)‖ ^ 2 := by
  rw [← cellDerivativeEnergy_real m f g hf hg hpf hpg]
  exact cell_energy_le_norm_sq m (ofRealPeriodicVector f hf hpf) (ofRealPeriodicVector g hg hpg)

theorem directionalSymbol_norm_le (k : Frequency) (d : ℝ × ℝ) :
    ‖directionalSymbol k d‖ ≤
      (2 * Real.pi * (|d.1| + |d.2|)) * sobolevWeight 1 k := by
  unfold directionalSymbol
  calc
    _ ≤ ‖(d.1 : ℂ) * symbol k 0‖ + ‖(d.2 : ℂ) * symbol k 1‖ := norm_add_le _ _
    _ = |d.1| * ‖symbol k 0‖ + |d.2| * ‖symbol k 1‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |d.1| * ((2 * Real.pi) * sobolevWeight 1 k) +
        |d.2| * ((2 * Real.pi) * sobolevWeight 1 k) :=
      add_le_add (mul_le_mul_of_nonneg_left (coordinateSymbol_norm_le k 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (coordinateSymbol_norm_le k 1) (abs_nonneg _))
    _ = _ := by ring

theorem norm_vectorDirectional_le (m : ℕ) (u : SmoothVector) (d : ℝ × ℝ) :
    ‖ofSmoothVector m (vectorDirectional u d)‖ ≤
      (2 * Real.pi * (|d.1| + |d.2|)) * ‖ofSmoothVector (m + 1) u‖ := by
  apply norm_le_of_multiplier _ _ (fun k => directionalSymbol k d) (by positivity)
  · exact vectorDirectional_fourier u d
  · intro k
    calc
      _ ≤ sobolevWeight (m : ℝ) k *
          ((2 * Real.pi * (|d.1| + |d.2|)) * sobolevWeight 1 k) :=
        mul_le_mul_of_nonneg_left (directionalSymbol_norm_le k d) (sobolevWeight_pos _ _).le
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, sobolevWeight_add]; ring

theorem norm_directionalSobolev_le (m : ℕ) (u : SmoothVector) (d : ℝ × ℝ) :
    ‖directionalSobolev m u d‖ ≤
      (2 * Real.pi * (|d.1| + |d.2|)) * ‖ofSmoothVector (m + 1) u‖ :=
  norm_vectorDirectional_le m u d

theorem norm_planarDirectional_le (m : ℕ) (u : ℝ × ℝ → ℝ × ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (d : ℝ × ℝ) :
    ‖CoreTransportSobolev.planarSobolev m (planarDirectional u d)
      (planarDirectional_contDiff u hu d) (planarDirectional_periodic u hp d)‖ ≤
      (2 * Real.pi * (|d.1| + |d.2|)) *
        ‖CoreTransportSobolev.planarSobolev (m + 1) u hu hp‖ := by
  unfold CoreTransportSobolev.planarSobolev
  rw [← vectorDirectional_ofPeriodicPlanar]
  exact norm_vectorDirectional_le m (SobolevLens.ofPeriodicPlanar u hu hp) d

end FlowAnalysis.SobolevDerivativeBounds
