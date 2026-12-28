module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalHighEnergy
public import FlowAnalysis.SobolevH1Product

@[expose] public section

/-!
# Cubic transport energy at every integer order at least three

The original endpoint m = 3 has a balanced Leibniz split with two derivatives
on each factor. The actual H1 by H1 to L2 product theorem controls this term;
all other splits use the existing H2-to-uniform embedding. The genuine
physical leading transport cancels, and the original derivative-energy
pairing therefore satisfies the cubic bound at m = 3 as well as higher
integer orders. No energy or multiplication estimate is assumed.
-/

noncomputable section

namespace FlowAnalysis.SharpNonlinearEnergy

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev TorusSolenoidal TorusDerivatives
open PhysicalEnergy DerivativeEnergyCancellation SobolevScale SobolevProduct
open SobolevProductSplits SobolevProductEstimates
open PeriodicSobolev SobolevDerivativeBounds
open PhysicalHighEnergy

abbrev Plane := ℝ × ℝ

def splitConstant (m : ℕ) : ℝ := PhysicalHighEnergy.splitConstant m +
  SobolevH1Product.productConstant * derivativeFactor m ^ 2

theorem splitConstant_nonneg (m : ℕ) : 0 ≤ splitConstant m :=
  add_nonneg (PhysicalHighEnergy.splitConstant_nonneg m)
    (mul_nonneg SobolevH1Product.productConstant_nonneg (sq_nonneg _))

set_option maxHeartbeats 800000 in
/-- The endpoint balanced split uses actual H1 multiplication; the other
splits choose the factor on which the uniform embedding costs two orders. -/
theorem nonleading_transport_product_norm_le (m : ℕ) (hm : 3 ≤ m)
    (u v : SmoothVector) (j : Fin 2) (js : List (Fin 2)) (hjs : js.length ≤ m)
    (lr : List (Fin 2) × List (Fin 2)) (hlr : lr ∈ nonleadingSplits js) :
    ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
      (vectorDerivativeWord (vectorDerivativeWord v [j]) lr.2) j)‖ ≤
      splitConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by
  have hlen := nonleadingSplits_lengths js lr hlr
  have hleft := nonleadingSplits_left_pos js lr hlr
  have hl : lr.1.length ≤ m := by omega
  have hr : (j :: lr.2).length ≤ m := by simp only [List.length_cons]; omega
  have hC := embeddingConstant_nonneg
  have hD := derivativeFactor_nonneg m
  have hbase : PhysicalHighEnergy.splitConstant m ≤ splitConstant m :=
    le_add_of_nonneg_right (mul_nonneg SobolevH1Product.productConstant_nonneg (sq_nonneg _))
  have hmiddle : SobolevH1Product.productConstant * derivativeFactor m ^ 2 ≤ splitConstant m :=
    le_add_of_nonneg_left (PhysicalHighEnergy.splitConstant_nonneg m)
  change ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
    (vectorDerivativeWord v (j :: lr.2)) j)‖ ≤ _
  by_cases hs : 2 + lr.1.length ≤ m
  · have hu₂ := norm_word_le_order m 2 u lr.1 hs
    have hv₀ := norm_word_L2_le_order m v (j :: lr.2) hr
    calc
      _ ≤ embeddingConstant * ‖ofSmoothVector 2 (vectorDerivativeWord u lr.1)‖ *
          ‖vectorL2 (vectorDerivativeWord v (j :: lr.2))‖ :=
        SobolevProduct.componentProduct_L2_norm_le _ _ j
      _ ≤ embeddingConstant * (derivativeFactor m * ‖ofSmoothVector m u‖) *
          (derivativeFactor m * ‖ofSmoothVector m v‖) := by gcongr
      _ ≤ PhysicalHighEnergy.splitConstant m * ‖ofSmoothVector m u‖ *
          ‖ofSmoothVector m v‖ := by
        unfold PhysicalHighEnergy.splitConstant
        have hn : 0 ≤ embeddingConstant * derivativeFactor m ^ 2 *
            ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by positivity
        nlinarith only [hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbase (norm_nonneg _)) (norm_nonneg _)
  · by_cases ht : 2 + (j :: lr.2).length ≤ m
    · have hu₀ := norm_word_L2_le_order m u lr.1 hl
      have hv₂ := norm_word_le_order m 2 v (j :: lr.2) ht
      calc
        _ ≤ 2 * embeddingConstant * ‖ofSmoothVector 2 (vectorDerivativeWord v (j :: lr.2))‖ *
            ‖vectorL2 (vectorDerivativeWord u lr.1)‖ := componentProduct_L2_norm_le_swap _ _ j
        _ ≤ 2 * embeddingConstant * (derivativeFactor m * ‖ofSmoothVector m v‖) *
            (derivativeFactor m * ‖ofSmoothVector m u‖) := by gcongr
        _ = PhysicalHighEnergy.splitConstant m * ‖ofSmoothVector m u‖ *
            ‖ofSmoothVector m v‖ := by unfold PhysicalHighEnergy.splitConstant; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbase (norm_nonneg _)) (norm_nonneg _)
    · have hu₁ : 1 + lr.1.length ≤ m := by
        simp only [List.length_cons] at hr ht
        omega
      have hv₁ : 1 + (j :: lr.2).length ≤ m := by
        simp only [List.length_cons] at hr ht ⊢
        omega
      have hU := norm_word_le_order m 1 u lr.1 hu₁
      have hV := norm_word_le_order m 1 v (j :: lr.2) hv₁
      have hP := SobolevH1Product.productConstant_nonneg
      calc
        _ ≤ SobolevH1Product.productConstant *
            ‖ofSmoothVector 1 (vectorDerivativeWord u lr.1)‖ *
            ‖ofSmoothVector 1 (vectorDerivativeWord v (j :: lr.2))‖ :=
          SobolevH1Product.componentProduct_L2_norm_le _ _ j
        _ ≤ SobolevH1Product.productConstant *
            (derivativeFactor m * ‖ofSmoothVector m u‖) *
            (derivativeFactor m * ‖ofSmoothVector m v‖) := by gcongr
        _ = (SobolevH1Product.productConstant * derivativeFactor m ^ 2) *
            ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmiddle (norm_nonneg _)) (norm_nonneg _)

def productCommutatorConstant (m : ℕ) : ℝ := (2 : ℝ) ^ m * splitConstant m

theorem productCommutatorConstant_nonneg (m : ℕ) : 0 ≤ productCommutatorConstant m :=
  mul_nonneg (by positivity) (splitConstant_nonneg m)

theorem component_transport_commutator_norm_le (m : ℕ) (hm : 3 ≤ m)
    (u v : SmoothVector) (j : Fin 2) (js : List (Fin 2)) (hjs : js.length ≤ m) :
    ‖componentCommutator u (vectorDerivativeWord v [j]) j js‖ ≤
      productCommutatorConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by
  rw [componentCommutator_eq_nonleading]
  have hcard : ((nonleadingSplits js).length : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (nonleadingSplits_length_le js).trans
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hjs)
  have hnonneg : 0 ≤ splitConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ :=
    mul_nonneg (mul_nonneg (splitConstant_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ ≤ ((nonleadingSplits js).length : ℝ) *
        (splitConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖) :=
      norm_list_sum_le_length _ _ _ (fun lr hlr =>
        nonleading_transport_product_norm_le m hm u v j js hjs lr hlr)
    _ ≤ (2 : ℝ) ^ m * (splitConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖) :=
      mul_le_mul_of_nonneg_right hcard hnonneg
    _ = _ := by unfold productCommutatorConstant; ring

def transportCommutatorConstant (m : ℕ) : ℝ := 2 * productCommutatorConstant m

theorem transportCommutatorConstant_nonneg (m : ℕ) :
    0 ≤ transportCommutatorConstant m :=
  mul_nonneg (by norm_num) (productCommutatorConstant_nonneg m)

theorem quotientCommutator_norm_le (m : ℕ) (hm : 3 ≤ m)
    (u v : SmoothVector) (js : List (Fin 2)) (hjs : js.length ≤ m) :
    ‖quotientCommutator u v js‖ ≤
      transportCommutatorConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by
  rw [quotientCommutator_eq_components]
  calc
    _ ≤ ‖componentCommutator u (vectorDerivativeWord v [0]) 0 js‖ +
        ‖componentCommutator u (vectorDerivativeWord v [1]) 1 js‖ := norm_add_le _ _
    _ ≤ productCommutatorConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ +
        productCommutatorConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ :=
      add_le_add (component_transport_commutator_norm_le m hm u v 0 js hjs)
        (component_transport_commutator_norm_le m hm u v 1 js hjs)
    _ = _ := by unfold transportCommutatorConstant; ring

theorem transportCommutator_norm_le (m : ℕ) (hm : 3 ≤ m)
    (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    ‖transportCommutator u v hu hv hup hvp js‖ ≤
      transportCommutatorConstant m * ‖planarSobolev m u hu hup‖ *
        ‖planarSobolev m v hv hvp‖ := by
  rw [transportCommutator_eq_quotient]
  exact quotientCommutator_norm_le m hm _ _ js hjs

def wordEnergyConstant (m : ℕ) : ℝ :=
  transportCommutatorConstant m * derivativeFactor m

theorem wordEnergyConstant_nonneg (m : ℕ) : 0 ≤ wordEnergyConstant m :=
  mul_nonneg (transportCommutatorConstant_nonneg m) (derivativeFactor_nonneg m)

/-- Genuine differentiated projected transport energy, with no derivative
loss on either original field. Solenoidality removes the leading term and
allows the actual Leray projection to be removed from the pairing. -/
theorem projected_transport_word_energy_le (m : ℕ) (hm : 3 ≤ m)
    (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdu : ∀ p, PhysicalStress.divergence u p = 0)
    (hdv : ∀ p, PhysicalStress.divergence v p = 0)
    (js : List (Fin 2)) (hjs : js.length ≤ m) :
    |(inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u v)
        (transport_contDiff hu hv) (transport_periodic hup hvp)) js)))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js))).re| ≤
        wordEnergyConstant m * ‖planarSobolev m u hu hup‖ *
          ‖planarSobolev m v hv hvp‖ ^ 2 := by
  rw [projected_transport_word_pairing_eq_commutator u v hu hv hup hvp hdu hdv js]
  have hc := transportCommutator_norm_le m hm u v hu hv hup hvp js hjs
  have hvw : ‖vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)‖ ≤
      derivativeFactor m * ‖planarSobolev m v hv hvp‖ :=
    norm_word_L2_le_order m _ js hjs
  have hC := transportCommutatorConstant_nonneg m
  have hD := derivativeFactor_nonneg m
  calc
    _ ≤ ‖inner ℂ (transportCommutator u v hu hv hup hvp js)
          (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js))‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖transportCommutator u v hu hv hup hvp js‖ *
          ‖vectorL2 (vectorDerivativeWord (ofPeriodicPlanar v hv hvp) js)‖ :=
      norm_inner_le_norm _ _
    _ ≤ (transportCommutatorConstant m * ‖planarSobolev m u hu hup‖ *
          ‖planarSobolev m v hv hvp‖) *
        (derivativeFactor m * ‖planarSobolev m v hv hvp‖) := by gcongr
    _ = _ := by unfold wordEnergyConstant; ring

def highEnergyConstant (m : ℕ) : ℝ :=
  (Fintype.card (MultiIndex m) : ℝ) * wordEnergyConstant m

theorem highEnergyConstant_nonneg (m : ℕ) : 0 ≤ highEnergyConstant m :=
  mul_nonneg (Nat.cast_nonneg _) (wordEnergyConstant_nonneg m)

theorem transportDerivativePairing_bound (m : ℕ) (hm : 3 ≤ m)
    (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p)
    (hdu : ∀ p, PhysicalStress.divergence u p = 0)
    (hdv : ∀ p, PhysicalStress.divergence v p = 0) :
    |transportDerivativePairing m u v hu hv hup hvp| ≤
      highEnergyConstant m * ‖planarSobolev m u hu hup‖ *
        ‖planarSobolev m v hv hvp‖ ^ 2 := by
  unfold transportDerivativePairing
  calc
    _ ≤ ∑ a : MultiIndex m,
        |(inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u v)
          (transport_contDiff hu hv) (transport_periodic hup hvp)) (coordinateIndices m a))))
          (derivativeField m (ofPeriodicPlanar v hv hvp) a)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : MultiIndex m,
        wordEnergyConstant m * ‖planarSobolev m u hu hup‖ *
          ‖planarSobolev m v hv hvp‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact projected_transport_word_energy_le m hm u v hu hv hup hvp hdu hdv
        (coordinateIndices m a) (coordinateIndices_length_le m a)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul];
                unfold highEnergyConstant; ring

/-- The genuine high-order cubic self-convection estimate needed by the
parameter-uniform energy bootstrap. No energy inequality is a hypothesis. -/
theorem selfConvectionDerivativePairing_bound (m : ℕ) (hm : 3 ≤ m)
    (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hdu : ∀ p, PhysicalStress.divergence u p = 0) :
    |transportDerivativePairing m u u hu hu hup hup| ≤
      highEnergyConstant m * ‖planarSobolev m u hu hup‖ ^ 3 := by
  convert transportDerivativePairing_bound m hm u u hu hu hup hup hdu hdu using 1
  ring

end FlowAnalysis.SharpNonlinearEnergy
