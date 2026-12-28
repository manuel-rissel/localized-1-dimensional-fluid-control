module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusCurl.Weak

/-! # The sharp gradient identity and all integer orders

The single-mode identity with the physical weight |k|² controls both
directions of the Sobolev estimates. Summability is proved before using
the series in the norm, including at order zero.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusCurl

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open FourierLeray SobolevNorm TorusDerivatives VorticityFourier
open scoped Topology ComplexConjugate

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

private theorem period_symbol (k : Frequency) (i : Fin 2) (z : ℂ) :
    (period : ℂ) * (symbol k i * PeriodicInverseLaplacian.inverseSymbol k * z) =
      Complex.I * (k i : ℂ) / (squaredFrequency k : ℂ) * z := by
  rw [PeriodicInverseLaplacian.inverseSymbol_eq, symbol, period]
  push_cast
  rw [div_eq_mul_inv]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases h : (squaredFrequency k : ℂ) = 0
  · simp [h]
  field_simp
  ring

private theorem K_components (w : L2) (k : Frequency) :
    modes (K w) k 0 = Complex.I * (k 1 : ℂ) / (squaredFrequency k : ℂ) * modes w k 0 ∧
    modes (K w) k 1 = -Complex.I * (k 0 : ℂ) / (squaredFrequency k : ℂ) * modes w k 0 := by
  rw [modes_K]
  constructor
  · rw [PiLp.smul_apply, smul_eq_mul, biotMultiplier_apply_zero, period_symbol]
  · rw [PiLp.smul_apply, smul_eq_mul, biotMultiplier_apply_one, mul_neg, period_symbol,
      neg_mul, neg_div, neg_mul]

/-- Equation (A.13) in the physical integer coordinates, with the zero
frequency set to zero by the same formula. -/
theorem K_coeff (w : L2) (k : ℤ × ℤ) :
    coeff (K w) k 0 = Complex.I * (k.2 : ℂ) / (waveSq k : ℂ) * coeff w k 0 ∧
    coeff (K w) k 1 = -Complex.I * (k.1 : ℂ) / (waveSq k : ℂ) * coeff w k 0 := by
  have h := K_components w (frequency k)
  simp only [mode_component, squaredFrequency_coordinates] at h
  exact h

private theorem mode_energy {w : L2} (hw : Scalar0 w) (k : Frequency) :
    squaredFrequency k * ‖modes (K w) k‖ ^ 2 = ‖modes w k‖ ^ 2 := by
  by_cases hk : k = 0
  · subst k
    rw [(mean_zero_iff _).mp hw.2.2, (mean_zero_iff _).mp (K_mean w)]
    simp
  obtain ⟨h₀, h₁⟩ := K_components w k
  have hp := squaredFrequency_pos k hk
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Fin.sum_univ_two, h₀, h₁, (slot_zero_iff _ _).mp hw.2.1]
  simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, norm_zero, mul_pow, div_pow, sq_abs]
  field_simp
  rw [squaredFrequency_coordinates]
  ring

theorem gradient_identity {w : L2} (hw : Scalar0 w) (hs : MemHs 1 (K w)) :
    hsNorm 1 (K w) ^ 2 = ordinaryL2Norm (K w) ^ 2 + ordinaryL2Norm w ^ 2 := by
  have he : Registry.dissipation (K w) = ‖w‖ ^ 2 := by
    rw [dissipation_sum, ← modes_norm w, FourierTranspose.norm_sq_eq_tsum]
    exact tsum_congr (mode_energy hw)
  rw [hsNorm_one_sq hs, he, ordinaryL2Norm, ordinaryL2Norm]
  ring

private theorem term (j : ℕ) (u : L2) (k : ℤ × ℤ) :
    hsTerm j u k = (1 + squaredFrequency (frequency k)) ^ j * ‖modes u (frequency k)‖ ^ 2 := by
  rw [modes_sq, squaredFrequency_coordinates]
  rfl

private theorem compare {u v : L2} {r s : ℕ} (hs : MemHs s v)
    (h : ∀ k, hsTerm r u k ≤ 2 * hsTerm s v k) :
    MemHs r u ∧ hsNorm r u ≤ 2 * hsNorm s v := by
  have hn (j : ℕ) (z : L2) (k : ℤ × ℤ) : 0 ≤ hsTerm j z k := by
    rw [term_eq]
    exact sq_nonneg _
  have hv : Summable (hsTerm s v) := hs
  have hu : Summable (hsTerm r u) :=
    Summable.of_nonneg_of_le (hn r u) h (hv.mul_left 2)
  have hsum := hu.tsum_le_tsum h (hv.mul_left 2)
  rw [tsum_mul_left] at hsum
  have hp : 0 ≤ ∑' k, hsTerm r u k := tsum_nonneg (hn r u)
  have hq : 0 ≤ ∑' k, hsTerm s v k := tsum_nonneg (hn s v)
  have hroot : Real.sqrt (∑' k, hsTerm r u k) ≤ 2 * Real.sqrt (∑' k, hsTerm s v k) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
    linarith
  refine ⟨hu, ?_⟩
  rw [hsNorm, hsNorm, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hroot period_pos.le

theorem K_bound {w : L2} {j : ℕ} (hw : Scalar0 w) (hs : MemHs j w) :
    MemHs (j+1) (K w) ∧ hsNorm (j+1) (K w) ≤ 2 * hsNorm j w := by
  apply compare hs
  intro k
  rw [term, term, ← mode_energy hw, pow_succ, mul_assoc, mul_left_comm (2 : ℝ)]
  have hq := SobolevScale.squaredFrequency_nonneg (frequency k)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hk : frequency k = 0
  · rw [hk, (mean_zero_iff _).mp (K_mean w)]
    simp
  rw [← mul_assoc (2 : ℝ)]
  have hg := PeriodicInverseLaplacian.squaredFrequency_ge_one (frequency k) hk
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem curl_bound {u w : L2} {j : ℕ} (hu : Velocity u) (hs : MemHs (j+1) u)
    (hw : IsCurl u w) : MemHs j w ∧ hsNorm j w ≤ 2 * hsNorm (j+1) u := by
  apply compare hs
  intro k
  rw [term, term, ← mode_energy hw.1, modes_K_curl hu.2 ((isCurl_iff _ _).mp hw).2,
    pow_succ (1 + squaredFrequency (frequency k)) j,
    mul_assoc ((1 + squaredFrequency (frequency k)) ^ j), mul_left_comm (2 : ℝ)]
  have hq := SobolevScale.squaredFrequency_nonneg (frequency k)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split_ifs
  · rw [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  · rw [← mul_assoc (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end Planar.Extras.TorusCurl
