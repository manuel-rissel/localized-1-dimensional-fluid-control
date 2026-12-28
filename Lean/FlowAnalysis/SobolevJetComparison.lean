module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PlaneTensorCoordinates
public import FlowAnalysis.PeriodicJetPullback

@[expose] public section

/-!
# Physical Frechet jet energies and the actual Fourier Sobolev norm

This module connects the operator-norm derivative energies used in the
pullback chain rule to the genuine Sobolev spaces of the project.  Coordinate
tensor evaluations are identified with actual derivative words, whose L2
norms have already been compared to the Fourier norm.  All norms concern
the same actual smooth real periodic field.
-/

noncomputable section

namespace FlowAnalysis.SobolevJetComparison

open Set MeasureTheory Concentration Periodization TorusFourier TorusSmooth SmoothSobolev
open SobolevLens CoreTransportSobolev PhysicalEnergy DerivativeEnergyCancellation
open SobolevDerivativeBounds PlaneTensorCoordinates DifferentiatedPullback
open PeriodicJetPullback FourierSobolevEnergy

abbrev Plane := ℝ × ℝ

def physicalJetEnergy (n : ℕ) (v : Plane → Plane) : ℝ :=
  jetEnergy (volume.restrict (cell 1)) n v

theorem physicalJetEnergy_nonneg (n : ℕ) (v : Plane → Plane) :
    0 ≤ physicalJetEnergy n v := jetEnergy_nonneg _ _ _

theorem integral_word_norm_sq_le (m : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p n, v (p + shift 1 n) = v p)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    (∫ p in cell 1,
      ‖directionalWord (js.map DistributionAffine2D.coordinateDirection) v p‖ ^ 2) ≤
      (2 * Real.pi) ^ (2 * m) * ‖planarSobolev m v hv hp‖ ^ 2 := by
  rw [directionalWord_eq_planarWord v hv js]
  have hw := planarWord_contDiff v hv js
  have hwp := planarWord_periodic v hp js
  have hn := norm_vectorDerivativeWord_L2_le (ofPeriodicPlanar v hv hp) js hjs
  rw [ofPeriodicPlanar_planarWord v hv hp js] at hn
  change ‖physicalL2 (planarWord v js) hw hwp‖ ≤
    (2 * Real.pi) ^ m * ‖planarSobolev m v hv hp‖ at hn
  calc
    _ ≤ ∫ p in cell 1, energyDensity (planarWord v js) p :=
      setIntegral_mono_on
        ((hw.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_cell 1))
        ((energyDensity_contDiff hw).continuous.continuousOn.integrableOn_compact
          (isCompact_cell 1)) (isCompact_cell 1).measurableSet
        (fun p _ => plane_norm_sq_le_energy (planarWord v js p))
    _ = ‖physicalL2 (planarWord v js) hw hwp‖ ^ 2 :=
      (physicalL2_norm_sq _ hw hwp).symm
    _ ≤ ((2 * Real.pi) ^ m * ‖planarSobolev m v hv hp‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm m 2]

/-- For each derivative order the comparison constant is independent of
the endpoint field and of the Sobolev order used to bound that derivative. -/
theorem exists_derivative_integral_le_sobolev (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, j ≤ m → ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p n, v (p + shift 1 n) = v p),
      (∫ p in cell 1, ‖iteratedFDeriv ℝ j v p‖ ^ 2) ≤
        C * (2 * Real.pi) ^ (2 * m) * ‖planarSobolev m v hv hp‖ ^ 2 := by
  classical
  obtain ⟨B, hB, hb⟩ := exists_norm_sq_le_coordinate_sq_sum (V := Plane) j
  refine ⟨B * (Fintype.card (Fin j → Fin 2) : ℝ), by positivity, ?_⟩
  intro m hj v hv hp
  have hint (a : Fin j → Fin 2) : IntegrableOn
      (fun p => ‖iteratedFDeriv ℝ j v p
        (fun i => Module.Basis.finTwoProd ℝ (a i))‖ ^ 2) (cell 1) := by
    simp_rw [iteratedFDeriv_coordinate_eq_word j v hv a]
    exact ((contDiff_directionalWord hv _).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_cell 1)
  calc
    _ ≤ ∫ p in cell 1, B * ∑ a : Fin j → Fin 2,
        ‖iteratedFDeriv ℝ j v p (fun i => Module.Basis.finTwoProd ℝ (a i))‖ ^ 2 :=
      setIntegral_mono_on (integrable_jet_derivative_sq j v hv)
        ((integrable_finsetSum _ (fun a _ => hint a)).const_mul B)
        (isCompact_cell 1).measurableSet (fun p _ => hb (iteratedFDeriv ℝ j v p))
    _ = B * ∑ a : Fin j → Fin 2, ∫ p in cell 1,
        ‖iteratedFDeriv ℝ j v p (fun i => Module.Basis.finTwoProd ℝ (a i))‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum _ (fun a _ => hint a)]
    _ ≤ B * ∑ _a : Fin j → Fin 2,
        (2 * Real.pi) ^ (2 * m) * ‖planarSobolev m v hv hp‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply Finset.sum_le_sum
      intro a _
      simp_rw [iteratedFDeriv_coordinate_eq_word j v hv a]
      exact integral_word_norm_sq_le m v hv hp (reversedCoordinates a)
        ((reversedCoordinates_length a).le.trans hj)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The full square-integrable Frechet jet through n is controlled by the
actual Fourier H^n norm, without a loss of endpoint derivatives. -/
theorem exists_physicalJetEnergy_le_sobolev (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → Plane)
      (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p),
      physicalJetEnergy n v ≤ C * ‖planarSobolev n v hv hp‖ ^ 2 := by
  classical
  choose C hC hb using exists_derivative_integral_le_sobolev
  refine ⟨(∑ j ∈ Finset.range (n + 1), C j) * (2 * Real.pi) ^ (2 * n),
    mul_nonneg (Finset.sum_nonneg (fun j _ => hC j)) (by positivity), ?_⟩
  intro v hv hp
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1),
        C j * (2 * Real.pi) ^ (2 * n) * ‖planarSobolev n v hv hp‖ ^ 2 := by
      unfold physicalJetEnergy jetEnergy
      apply Finset.sum_le_sum
      intro j hj
      exact hb j n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) v hv hp
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

theorem reversedCoordinates_const (n : ℕ) (j : Fin 2) :
    reversedCoordinates (fun _ : Fin n => j) = List.replicate n j := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reversedCoordinates, List.replicate_succ, ih]

theorem norm_basis_coordinate (j : Fin 2) : ‖Module.Basis.finTwoProd ℝ j‖ = 1 := by
  fin_cases j <;> simp

theorem plane_energy_le_two_norm_sq (z : Plane) : z.1 ^ 2 + z.2 ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  have h₀ := pow_le_pow_left₀ (norm_nonneg z.1) (norm_fst_le z) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg z.2) (norm_snd_le z) 2
  simp only [Real.norm_eq_abs, sq_abs] at h₀ h₁
  linarith

theorem planarWord_replicate_eq_tensor (n : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (j : Fin 2) (p : Plane) :
    planarWord v (List.replicate n j) p =
      iteratedFDeriv ℝ n v p (fun _ => Module.Basis.finTwoProd ℝ j) := by
  rw [iteratedFDeriv_coordinate_eq_word n v hv (fun _ => j) p,
    reversedCoordinates_const, directionalWord_eq_planarWord v hv]

theorem pure_word_energyDensity_le (n : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (j : Fin 2) (p : Plane) :
    energyDensity (planarWord v (List.replicate n j)) p ≤
      2 * ‖iteratedFDeriv ℝ n v p‖ ^ 2 := by
  have hn : ‖planarWord v (List.replicate n j) p‖ ≤ ‖iteratedFDeriv ℝ n v p‖ := by
    rw [planarWord_replicate_eq_tensor n v hv j p]
    simpa only [norm_basis_coordinate, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ n v p).le_opNorm (fun _ => Module.Basis.finTwoProd ℝ j)
  exact (plane_energy_le_two_norm_sq _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by norm_num))

theorem pure_word_L2_sq_le (n : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p)
    (j : Fin 2) :
    ‖vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hp) (List.replicate n j))‖ ^ 2 ≤
      2 * ∫ p in cell 1, ‖iteratedFDeriv ℝ n v p‖ ^ 2 := by
  rw [ofPeriodicPlanar_planarWord]
  change ‖physicalL2 _ _ _‖ ^ 2 ≤ _
  rw [physicalL2_norm_sq]
  calc
    _ ≤ ∫ p in cell 1, 2 * ‖iteratedFDeriv ℝ n v p‖ ^ 2 :=
      setIntegral_mono_on
        ((energyDensity_contDiff (planarWord_contDiff v hv _)).continuous.continuousOn.integrableOn_compact
          (isCompact_cell 1))
        ((integrable_jet_derivative_sq n v hv).const_mul 2)
        (isCompact_cell 1).measurableSet (fun p _ => pure_word_energyDensity_le n v hv j p)
    _ = _ := integral_const_mul _ _

theorem L2_sq_le_zero_derivative (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p) :
    ‖vectorL2 (ofPeriodicPlanar v hv hp)‖ ^ 2 ≤
      2 * ∫ p in cell 1, ‖iteratedFDeriv ℝ 0 v p‖ ^ 2 := by
  have hnil : vectorDerivativeWord (ofPeriodicPlanar v hv hp) [] =
      ofPeriodicPlanar v hv hp := by
    ext i q
    rfl
  simpa only [List.replicate_zero, hnil] using
    pure_word_L2_sq_le 0 v hv hp 0

theorem integral_derivative_sq_le_physicalJetEnergy (n : ℕ) (v : Plane → Plane)
    {j : ℕ} (hj : j ≤ n) :
    (∫ p in cell 1, ‖iteratedFDeriv ℝ j v p‖ ^ 2) ≤ physicalJetEnergy n v := by
  unfold physicalJetEnergy jetEnergy
  exact Finset.single_le_sum (fun i _ => integral_nonneg
    (fun p => sq_nonneg ‖iteratedFDeriv ℝ i v p‖))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Conversely, the genuine Fourier Sobolev norm is controlled by the
physical jet energy.  Zeroth and two pure derivatives already suffice. -/
theorem sobolev_sq_le_physicalJetEnergy (n : ℕ) (v : Plane → Plane)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : ∀ p k, v (p + shift 1 k) = v p) :
    ‖planarSobolev n v hv hp‖ ^ 2 ≤ (6 * 3 ^ n) * physicalJetEnergy n v := by
  let u := ofPeriodicPlanar v hv hp
  have h := FourierSobolevEnergy.norm_sq_le n (planarSobolev n v hv hp)
    (derivativeField n u (firstIndex n)) (derivativeField n u (secondIndex n))
    (fun k => by
      simpa only [multiSymbol_first, planarSobolev, ofSmoothVector_underlying, u] using
        derivativeField_fourier n u (firstIndex n) k)
    (fun k => by
      simpa only [multiSymbol_second, planarSobolev, ofSmoothVector_underlying, u] using
        derivativeField_fourier n u (secondIndex n) k)
  have hfirst : derivativeField n u (firstIndex n) =
      vectorL2 (vectorDerivativeWord u (List.replicate n 0)) := by
    simp only [derivativeField, coordinateIndices, firstIndex, List.replicate_zero, List.append_nil]
  have hsecond : derivativeField n u (secondIndex n) =
      vectorL2 (vectorDerivativeWord u (List.replicate n 1)) := by
    simp only [derivativeField, coordinateIndices, secondIndex, List.replicate_zero, List.nil_append]
  rw [hfirst, hsecond] at h
  have h₀ := L2_sq_le_zero_derivative v hv hp
  have h₁ := pure_word_L2_sq_le n v hv hp 0
  have h₂ := pure_word_L2_sq_le n v hv hp 1
  have he₀ := integral_derivative_sq_le_physicalJetEnergy n v (Nat.zero_le n)
  have heₙ := integral_derivative_sq_le_physicalJetEnergy n v (le_refl n)
  have he : ‖(planarSobolev n v hv hp).val‖ ^ 2 +
      ‖vectorL2 (vectorDerivativeWord u (List.replicate n 0))‖ ^ 2 +
      ‖vectorL2 (vectorDerivativeWord u (List.replicate n 1))‖ ^ 2 ≤
      6 * physicalJetEnergy n v := by
    change ‖vectorL2 (ofPeriodicPlanar v hv hp)‖ ^ 2 +
      ‖vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hp) (List.replicate n 0))‖ ^ 2 +
      ‖vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hp) (List.replicate n 1))‖ ^ 2 ≤ _
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 3 ^ n)).trans_eq (by ring))

end FlowAnalysis.SobolevJetComparison
