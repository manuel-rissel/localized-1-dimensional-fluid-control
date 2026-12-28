module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalHighEnergy
public import FlowAnalysis.SobolevBackgroundProduct

@[expose] public section

/-!
# Actual higher derivative energy bound for a fixed smooth background

The leading transport of each differentiated unknown cancels by the actual
L² skew identity. Every remaining split has at most m derivatives on the
unknown; the other factor is the fixed smooth background and is controlled
in H^(m+3). Both terms of mixed convection are included. No derivative of
order m+1 of the unknown occurs on the right side of the energy estimate.
-/

noncomputable section

namespace FlowAnalysis.FixedBackgroundEnergy

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev TorusSolenoidal
open DerivativeEnergyCancellation SobolevScale SobolevProduct SobolevProductSplits
open SobolevProductEstimates SobolevBackgroundProduct PhysicalHighEnergy PeriodicSobolev

abbrev Plane := ℝ × ℝ

def backgroundSplitConstant (m : ℕ) : ℝ :=
  2 * embeddingConstant * derivativeFactor (m + 3) * derivativeFactor m

theorem backgroundSplitConstant_nonneg (m : ℕ) : 0 ≤ backgroundSplitConstant m :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) embeddingConstant_nonneg)
    (derivativeFactor_nonneg _)) (derivativeFactor_nonneg _)

theorem background_nonleading_product_norm_le (m : ℕ) (U v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) (hjs : js.length ≤ m)
    (lr : List (Fin 2) × List (Fin 2)) (hlr : lr ∈ nonleadingSplits js) :
    ‖vectorL2 (componentProduct (vectorDerivativeWord U lr.1)
      (vectorDerivativeWord (vectorDerivativeWord v [j]) lr.2) j)‖ ≤
      backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ := by
  have hlen := nonleadingSplits_lengths js lr hlr
  have hl := nonleadingSplits_left_pos js lr hlr
  have hU₂ := norm_word_le_order (m + 3) 2 U lr.1 (by omega)
  have hv₀ := norm_word_L2_le_order m v (j :: lr.2) (by simp only [List.length_cons]; omega)
  have hC := embeddingConstant_nonneg
  have hD := derivativeFactor_nonneg m
  have hDH := derivativeFactor_nonneg (m + 3)
  change ‖vectorL2 (componentProduct (vectorDerivativeWord U lr.1)
    (vectorDerivativeWord v (j :: lr.2)) j)‖ ≤ _
  calc
    _ ≤ embeddingConstant * ‖ofSmoothVector 2 (vectorDerivativeWord U lr.1)‖ *
        ‖vectorL2 (vectorDerivativeWord v (j :: lr.2))‖ := componentProduct_L2_norm_le _ _ j
    _ ≤ embeddingConstant * (derivativeFactor (m + 3) * ‖ofSmoothVector (m + 3) U‖) *
        (derivativeFactor m * ‖ofSmoothVector m v‖) := by gcongr
    _ ≤ _ := by
      unfold backgroundSplitConstant
      have h : 0 ≤ embeddingConstant * derivativeFactor (m + 3) * derivativeFactor m *
          ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ := by positivity
      nlinarith only [h]

/-- For the reverse transport all splits are allowed; the high norm is
placed on the differentiated background using the symmetric product bound. -/
theorem background_reverse_product_norm_le (m : ℕ) (U v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) (hjs : js.length ≤ m)
    (lr : List (Fin 2) × List (Fin 2)) (hlr : lr ∈ wordSplits js) :
    ‖vectorL2 (componentProduct (vectorDerivativeWord v lr.1)
      (vectorDerivativeWord (vectorDerivativeWord U [j]) lr.2) j)‖ ≤
      backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ := by
  have hlen := wordSplits_lengths js lr hlr
  have hv₀ := norm_word_L2_le_order m v lr.1 (by omega)
  have hU₂ := norm_word_le_order (m + 3) 2 U (j :: lr.2) (by simp only [List.length_cons]; omega)
  have hC := embeddingConstant_nonneg
  have hD := derivativeFactor_nonneg m
  have hDH := derivativeFactor_nonneg (m + 3)
  change ‖vectorL2 (componentProduct (vectorDerivativeWord v lr.1)
    (vectorDerivativeWord U (j :: lr.2)) j)‖ ≤ _
  calc
    _ ≤ 2 * embeddingConstant * ‖ofSmoothVector 2 (vectorDerivativeWord U (j :: lr.2))‖ *
        ‖vectorL2 (vectorDerivativeWord v lr.1)‖ := componentProduct_L2_norm_le_swap _ _ j
    _ ≤ 2 * embeddingConstant * (derivativeFactor (m + 3) * ‖ofSmoothVector (m + 3) U‖) *
        (derivativeFactor m * ‖ofSmoothVector m v‖) := by gcongr
    _ = _ := by unfold backgroundSplitConstant; ring

def backgroundComponentConstant (m : ℕ) : ℝ := (2 : ℝ) ^ m * backgroundSplitConstant m

theorem backgroundComponentConstant_nonneg (m : ℕ) : 0 ≤ backgroundComponentConstant m :=
  mul_nonneg (by positivity) (backgroundSplitConstant_nonneg m)

theorem background_componentCommutator_norm_le (m : ℕ) (U v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    ‖componentCommutator U (vectorDerivativeWord v [j]) j js‖ ≤
      backgroundComponentConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ := by
  rw [componentCommutator_eq_nonleading]
  have hcard : ((nonleadingSplits js).length : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (nonleadingSplits_length_le js).trans
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hjs)
  have hn : 0 ≤ backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ :=
    mul_nonneg (mul_nonneg (backgroundSplitConstant_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ ≤ ((nonleadingSplits js).length : ℝ) *
        (backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖) :=
      norm_list_sum_le_length _ _ _ (fun lr hlr =>
        background_nonleading_product_norm_le m U v j js hjs lr hlr)
    _ ≤ (2 : ℝ) ^ m *
        (backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖) :=
      mul_le_mul_of_nonneg_right hcard hn
    _ = _ := by unfold backgroundComponentConstant; ring

theorem background_reverse_component_word_norm_le (m : ℕ) (U v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    ‖vectorL2 (vectorDerivativeWord (componentProduct v (vectorDerivativeWord U [j]) j) js)‖ ≤
      backgroundComponentConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ := by
  rw [derivativeWord_componentProduct_expansion]
  have hcard : ((wordSplits js).length : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [wordSplits_length]
    exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hjs
  have hn : 0 ≤ backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ :=
    mul_nonneg (mul_nonneg (backgroundSplitConstant_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ ≤ ((wordSplits js).length : ℝ) *
        (backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖) :=
      norm_list_sum_le_length _ _ _ (fun lr hlr =>
        background_reverse_product_norm_le m U v j js hjs lr hlr)
    _ ≤ (2 : ℝ) ^ m *
        (backgroundSplitConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖) :=
      mul_le_mul_of_nonneg_right hcard hn
    _ = _ := by unfold backgroundComponentConstant; ring

def backgroundTransportConstant (m : ℕ) : ℝ := 2 * backgroundComponentConstant m

theorem backgroundTransportConstant_nonneg (m : ℕ) : 0 ≤ backgroundTransportConstant m :=
  mul_nonneg (by norm_num) (backgroundComponentConstant_nonneg m)

theorem background_quotientCommutator_norm_le (m : ℕ) (U v : SmoothVector)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    ‖quotientCommutator U v js‖ ≤
      backgroundTransportConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ := by
  rw [quotientCommutator_eq_components]
  calc
    _ ≤ ‖componentCommutator U (vectorDerivativeWord v [0]) 0 js‖ +
        ‖componentCommutator U (vectorDerivativeWord v [1]) 1 js‖ := norm_add_le _ _
    _ ≤ backgroundComponentConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ +
        backgroundComponentConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ :=
      add_le_add (background_componentCommutator_norm_le m U v 0 js hjs)
        (background_componentCommutator_norm_le m U v 1 js hjs)
    _ = _ := by unfold backgroundTransportConstant; ring

theorem background_reverse_transport_word_norm_le (m : ℕ) (U v : SmoothVector)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    ‖vectorL2 (vectorDerivativeWord (quotientTransport v U) js)‖ ≤
      backgroundTransportConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ := by
  rw [quotientTransport, vectorDerivativeWord_add, vectorL2_add]
  calc
    _ ≤ ‖vectorL2 (vectorDerivativeWord (componentProduct v (vectorDerivativeWord U [0]) 0) js)‖ +
        ‖vectorL2 (vectorDerivativeWord (componentProduct v (vectorDerivativeWord U [1]) 1) js)‖ :=
      norm_add_le _ _
    _ ≤ backgroundComponentConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ +
        backgroundComponentConstant m * ‖ofSmoothVector (m + 3) U‖ * ‖ofSmoothVector m v‖ :=
      add_le_add (background_reverse_component_word_norm_le m U v 0 js hjs)
        (background_reverse_component_word_norm_le m U v 1 js hjs)
    _ = _ := by unfold backgroundTransportConstant; ring

theorem ofPeriodicPlanar_add (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ofPeriodicPlanar (fun p => u p + v p) (hu.add hv)
      (fun p n => congrArg₂ (· + ·) (hp p n) (hvp p n)) =
      vectorAdd (ofPeriodicPlanar u hu hp) (ofPeriodicPlanar v hv hvp) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i <;> exact Complex.ofReal_add _ _

theorem ofPeriodicPlanar_physicalMixed (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ofPeriodicPlanar (physicalMixed U v) (physicalMixed_contDiff hU hv)
      (physicalMixed_periodic hUp hvp) =
      vectorAdd (quotientTransport (ofPeriodicPlanar U hU hUp) (ofPeriodicPlanar v hv hvp))
        (quotientTransport (ofPeriodicPlanar v hv hvp) (ofPeriodicPlanar U hU hUp)) := by
  unfold physicalMixed
  rw [ofPeriodicPlanar_add _ _ (transport_contDiff hU hv) (transport_contDiff hv hU)
    (transport_periodic hUp hvp) (transport_periodic hvp hUp),
    ofPeriodicPlanar_transport U v hU hv hUp hvp, ofPeriodicPlanar_transport v U hv hU hvp hUp]

theorem mixed_word_pairing_eq_commutator (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdivU : ∀ p, PhysicalStress.divergence U p = 0)
    (hdivv : ∀ p, PhysicalStress.divergence v p = 0) (js : List (Fin 2)) :
    inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (physicalMixed U v)
        (physicalMixed_contDiff hU hv) (physicalMixed_periodic hUp hvp)) js)))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)) =
    inner ℂ (quotientCommutator (ofPeriodicPlanar U hU hUp) (ofPeriodicPlanar v hv hvp) js +
      vectorL2 (vectorDerivativeWord (quotientTransport
        (ofPeriodicPlanar v hv hvp) (ofPeriodicPlanar U hU hUp)) js))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)) := by
  have hc := transport_word_pairing_eq_commutator U v hU hv hUp hvp hdivU js
  rw [ofPeriodicPlanar_transport U v hU hv hUp hvp,
    transportCommutator_eq_quotient U v hU hv hUp hvp js] at hc
  rw [projected_word_pairing _ _ (ofPeriodicPlanar_hasZeroDivergence v hv hvp hdivv),
    ofPeriodicPlanar_physicalMixed U v hU hv hUp hvp, vectorDerivativeWord_add, vectorL2_add,
    inner_add_left, hc, ← inner_add_left]

def backgroundEnergyConstant (m : ℕ) : ℝ :=
  2 * backgroundTransportConstant m * derivativeFactor m

theorem backgroundEnergyConstant_nonneg (m : ℕ) : 0 ≤ backgroundEnergyConstant m :=
  mul_nonneg (mul_nonneg (by norm_num) (backgroundTransportConstant_nonneg m))
    (derivativeFactor_nonneg m)

/-- The actual differentiated projected mixed-convection energy loses no
derivative of the unknown. The only higher norm belongs to the fixed background. -/
theorem fixed_background_word_energy_bound (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdivU : ∀ p, PhysicalStress.divergence U p = 0)
    (hdivv : ∀ p, PhysicalStress.divergence v p = 0)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    |(inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (physicalMixed U v)
        (physicalMixed_contDiff hU hv) (physicalMixed_periodic hUp hvp)) js)))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js))).re| ≤
      backgroundEnergyConstant m * ‖planarSobolev (m + 3) U hU hUp‖ *
        ‖planarSobolev m v hv hvp‖ ^ 2 := by
  let uS := ofPeriodicPlanar U hU hUp
  let vS := ofPeriodicPlanar v hv hvp
  rw [mixed_word_pairing_eq_commutator U v hU hv hUp hvp hdivU hdivv js]
  have hc := background_quotientCommutator_norm_le m uS vS js hjs
  have hr := background_reverse_transport_word_norm_le m uS vS js hjs
  have ht := norm_word_L2_le_order m vS js hjs
  have hB := backgroundTransportConstant_nonneg m
  have hD := derivativeFactor_nonneg m
  calc
    _ ≤ ‖inner ℂ (quotientCommutator uS vS js +
          vectorL2 (vectorDerivativeWord (quotientTransport vS uS) js))
        (vectorL2 (vectorDerivativeWord vS js))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖quotientCommutator uS vS js +
          vectorL2 (vectorDerivativeWord (quotientTransport vS uS) js)‖ *
        ‖vectorL2 (vectorDerivativeWord vS js)‖ := norm_inner_le_norm _ _
    _ ≤ (‖quotientCommutator uS vS js‖ +
          ‖vectorL2 (vectorDerivativeWord (quotientTransport vS uS) js)‖) *
        ‖vectorL2 (vectorDerivativeWord vS js)‖ :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ ≤ (backgroundTransportConstant m * ‖ofSmoothVector (m + 3) uS‖ * ‖ofSmoothVector m vS‖ +
          backgroundTransportConstant m * ‖ofSmoothVector (m + 3) uS‖ * ‖ofSmoothVector m vS‖) *
        (derivativeFactor m * ‖ofSmoothVector m vS‖) := by gcongr
    _ = _ := by
      change _ = backgroundEnergyConstant m * ‖ofSmoothVector (m + 3) uS‖ *
        ‖ofSmoothVector m vS‖ ^ 2
      unfold backgroundEnergyConstant
      ring

def backgroundDerivativePairing (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) : ℝ :=
  ∑ a : MultiIndex m,
    (inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (physicalMixed U v)
      (physicalMixed_contDiff hU hv) (physicalMixed_periodic hUp hvp)) (coordinateIndices m a))))
      (derivativeField m (ofPeriodicPlanar v hv hvp) a)).re

theorem fixed_background_derivative_energy_bound (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdivU : ∀ p, PhysicalStress.divergence U p = 0)
    (hdivv : ∀ p, PhysicalStress.divergence v p = 0) :
    |backgroundDerivativePairing m U v hU hv hUp hvp| ≤
      (Fintype.card (MultiIndex m) : ℝ) * backgroundEnergyConstant m *
        ‖planarSobolev (m + 3) U hU hUp‖ * ‖planarSobolev m v hv hvp‖ ^ 2 := by
  unfold backgroundDerivativePairing
  calc
    _ ≤ ∑ a : MultiIndex m, |(inner ℂ (leray (vectorL2 (vectorDerivativeWord
          (ofPeriodicPlanar (physicalMixed U v) (physicalMixed_contDiff hU hv)
            (physicalMixed_periodic hUp hvp)) (coordinateIndices m a))))
          (derivativeField m (ofPeriodicPlanar v hv hvp) a)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : MultiIndex m, backgroundEnergyConstant m *
        ‖planarSobolev (m + 3) U hU hUp‖ * ‖planarSobolev m v hv hvp‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply fixed_background_word_energy_bound m U v hU hv hUp hvp hdivU hdivv
      simpa only [coordinateIndices, List.length_append, List.length_replicate] using a.property
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end FlowAnalysis.FixedBackgroundEnergy
