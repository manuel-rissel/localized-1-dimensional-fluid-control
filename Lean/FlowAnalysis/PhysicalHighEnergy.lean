module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.DerivativeEnergyCancellation
public import FlowAnalysis.SobolevProductSplits
public import FlowAnalysis.SobolevProductEstimates
public import FlowAnalysis.SobolevDerivativeBounds

@[expose] public section

/-!
# Actual higher derivative transport energy

For integer order at least four, every nonleading Leibniz split in
differentiated transport has one factor with at least two Sobolev orders
available. The proved H2-to-uniform embedding and actual product estimate
bound these terms without losing an order of the unknown velocity.
The genuine leading transport energy cancels by DerivativeEnergyCancellation.
-/

noncomputable section

namespace FlowAnalysis.PhysicalHighEnergy

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev TorusSolenoidal TorusDerivatives
open PhysicalEnergy DerivativeEnergyCancellation SobolevScale SobolevProduct
open SobolevProductSplits SobolevProductEstimates
open PeriodicSobolev SobolevDerivativeBounds

abbrev Plane := ℝ × ℝ

def derivativeFactor (m : ℕ) : ℝ := (2 * Real.pi) ^ m

theorem derivativeFactor_nonneg (m : ℕ) : 0 ≤ derivativeFactor m := by
  unfold derivativeFactor
  positivity

theorem norm_word_le_order (m r : ℕ) (u : SmoothVector) (js : List (Fin 2))
    (h : r + js.length ≤ m) :
    ‖ofSmoothVector r (vectorDerivativeWord u js)‖ ≤
      derivativeFactor m * ‖ofSmoothVector m u‖ := by
  apply (norm_vectorDerivativeWord_le r u js).trans
  apply mul_le_mul
  · exact pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega : js.length ≤ m)
  · exact norm_ofSmoothVector_mono h u
  · exact norm_nonneg _
  · exact derivativeFactor_nonneg m

theorem norm_word_L2_le_order (m : ℕ) (u : SmoothVector) (js : List (Fin 2))
    (h : js.length ≤ m) :
    ‖vectorL2 (vectorDerivativeWord u js)‖ ≤ derivativeFactor m * ‖ofSmoothVector m u‖ := by
  rw [← norm_ofSmoothVector_zero]
  exact norm_word_le_order m 0 u js (by simpa only [zero_add] using h)

theorem list_sum_partition {α E : Type*} [AddCommMonoid E]
    (l : List α) (p : α → Bool) (f : α → E) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih, add_assoc, add_left_comm]

theorem norm_list_sum_le_length {α E : Type*} [NormedAddCommGroup E]
    (l : List α) (f : α → E) (C : ℝ) (h : ∀ x ∈ l, ‖f x‖ ≤ C) :
    ‖(l.map f).sum‖ ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ‖f a‖ + ‖(l.map f).sum‖ := norm_add_le _ _
      _ ≤ C + (l.length : ℝ) * C := add_le_add (h a (by simp))
        (ih (fun x hx => h x (by simp [hx])))
      _ = _ := by ring

/-- An actual derivative/product commutator in the genuine L2 space. -/
def componentCommutator (u v : SmoothVector) (j : Fin 2) (js : List (Fin 2)) : TorusL2 :=
  vectorL2 (vectorDerivativeWord (componentProduct u v j) js) -
    vectorL2 (componentProduct u (vectorDerivativeWord v js) j)

theorem componentCommutator_eq_nonleading (u v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) :
    componentCommutator u v j js =
      ((nonleadingSplits js).map (fun lr => vectorL2 (componentProduct
        (vectorDerivativeWord u lr.1) (vectorDerivativeWord v lr.2) j))).sum := by
  unfold componentCommutator
  rw [derivativeWord_componentProduct_expansion]
  have h := list_sum_partition (wordSplits js) (fun lr => lr.1.isEmpty)
    (fun lr => vectorL2 (componentProduct
      (vectorDerivativeWord u lr.1) (vectorDerivativeWord v lr.2) j))
  rw [wordSplits_filter_left_empty] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [h]
  have hn : vectorDerivativeWord u [] = u := by
    ext i q
    rfl
  rw [hn]
  change (_ + _) - _ = _
  unfold nonleadingSplits
  abel

def splitConstant (m : ℕ) : ℝ := 2 * embeddingConstant * derivativeFactor m ^ 2

theorem splitConstant_nonneg (m : ℕ) : 0 ≤ splitConstant m := by
  unfold splitConstant
  exact mul_nonneg (mul_nonneg (by norm_num) embeddingConstant_nonneg) (sq_nonneg _)

/-- The order-counting step: each nonleading transport split has both
factors at order at most m, and one at order at most m-2 when m is at least
four. The supplied Sobolev norms are those of the original actual fields. -/
theorem nonleading_transport_product_norm_le (m : ℕ) (hm : 4 ≤ m)
    (u v : SmoothVector) (j : Fin 2) (js : List (Fin 2)) (hjs : js.length ≤ m)
    (lr : List (Fin 2) × List (Fin 2)) (hlr : lr ∈ nonleadingSplits js) :
    ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
      (vectorDerivativeWord (vectorDerivativeWord v [j]) lr.2) j)‖ ≤
      splitConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by
  have hlen := nonleadingSplits_lengths js lr hlr
  have hleft := nonleadingSplits_left_pos js lr hlr
  have hl : lr.1.length ≤ m := by omega
  have hr : (j :: lr.2).length ≤ m := by simp only [List.length_cons]; omega
  have hsmall : 2 + lr.1.length ≤ m ∨ 2 + (j :: lr.2).length ≤ m := by
    simp only [List.length_cons]
    omega
  have hC := embeddingConstant_nonneg
  have hD := derivativeFactor_nonneg m
  change ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
    (vectorDerivativeWord v (j :: lr.2)) j)‖ ≤ _
  rcases hsmall with hs | hs
  · have hu₂ := norm_word_le_order m 2 u lr.1 hs
    have hv₀ := norm_word_L2_le_order m v (j :: lr.2) hr
    calc
      _ ≤ embeddingConstant * ‖ofSmoothVector 2 (vectorDerivativeWord u lr.1)‖ *
          ‖vectorL2 (vectorDerivativeWord v (j :: lr.2))‖ := componentProduct_L2_norm_le _ _ j
      _ ≤ embeddingConstant * (derivativeFactor m * ‖ofSmoothVector m u‖) *
          (derivativeFactor m * ‖ofSmoothVector m v‖) := by gcongr
      _ ≤ splitConstant m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by
        unfold splitConstant
        have hnonneg : 0 ≤ embeddingConstant * derivativeFactor m ^ 2 *
            ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by positivity
        nlinarith only [hnonneg]
  · have hu₀ := norm_word_L2_le_order m u lr.1 hl
    have hv₂ := norm_word_le_order m 2 v (j :: lr.2) hs
    calc
      _ ≤ 2 * embeddingConstant * ‖ofSmoothVector 2 (vectorDerivativeWord v (j :: lr.2))‖ *
          ‖vectorL2 (vectorDerivativeWord u lr.1)‖ := componentProduct_L2_norm_le_swap _ _ j
      _ ≤ 2 * embeddingConstant * (derivativeFactor m * ‖ofSmoothVector m v‖) *
          (derivativeFactor m * ‖ofSmoothVector m u‖) := by gcongr
      _ = _ := by unfold splitConstant; ring

def productCommutatorConstant (m : ℕ) : ℝ := (2 : ℝ) ^ m * splitConstant m

theorem productCommutatorConstant_nonneg (m : ℕ) : 0 ≤ productCommutatorConstant m :=
  mul_nonneg (by positivity) (splitConstant_nonneg m)

theorem component_transport_commutator_norm_le (m : ℕ) (hm : 4 ≤ m)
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

/-- The derivative commutator of the actual coordinate transport formula. -/
def quotientCommutator (u v : SmoothVector) (js : List (Fin 2)) : TorusL2 :=
  vectorL2 (vectorDerivativeWord (quotientTransport u v) js) -
    vectorL2 (quotientTransport u (vectorDerivativeWord v js))

theorem quotientCommutator_eq_components (u v : SmoothVector) (js : List (Fin 2)) :
    quotientCommutator u v js =
      componentCommutator u (vectorDerivativeWord v [0]) 0 js +
        componentCommutator u (vectorDerivativeWord v [1]) 1 js := by
  simp only [quotientCommutator, quotientTransport, vectorDerivativeWord_add,
    vectorL2_add, componentCommutator]
  rw [vectorWord_commute v js [0], vectorWord_commute v js [1]]
  abel

def transportCommutatorConstant (m : ℕ) : ℝ := 2 * productCommutatorConstant m

theorem transportCommutatorConstant_nonneg (m : ℕ) :
    0 ≤ transportCommutatorConstant m :=
  mul_nonneg (by norm_num) (productCommutatorConstant_nonneg m)

theorem quotientCommutator_norm_le (m : ℕ) (hm : 4 ≤ m)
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

/-- The independently defined physical Frechet commutator is exactly the
quotient commutator already expanded and estimated above. -/
theorem transportCommutator_eq_quotient (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) (js : List (Fin 2)) :
    transportCommutator u v hu hv hup hvp js =
      quotientCommutator (ofPeriodicPlanar u hu hup) (ofPeriodicPlanar v hv hvp) js := by
  unfold transportCommutator quotientCommutator
  change _ - vectorL2 (ofPeriodicPlanar _ _ _) = _
  rw [ofPeriodicPlanar_transport u v hu hv hup hvp,
    ofPeriodicPlanar_transport u (planarWord v js) hu (planarWord_contDiff v hv js)
      hup (planarWord_periodic v hvp js), ← ofPeriodicPlanar_planarWord v hv hvp js]

theorem transportCommutator_norm_le (m : ℕ) (hm : 4 ≤ m)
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
theorem projected_transport_word_energy_le (m : ℕ) (hm : 4 ≤ m)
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

/-- The finite energy pairing uses the actual coordinate derivatives up
to order m, the actual physical transport, and the full Leray operator. -/
def transportDerivativePairing (m : ℕ) (u v : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) : ℝ :=
  ∑ a : MultiIndex m,
    (inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u v)
        (transport_contDiff hu hv) (transport_periodic hup hvp)) (coordinateIndices m a))))
      (derivativeField m (ofPeriodicPlanar v hv hvp) a)).re

def highEnergyConstant (m : ℕ) : ℝ :=
  (Fintype.card (MultiIndex m) : ℝ) * wordEnergyConstant m

theorem highEnergyConstant_nonneg (m : ℕ) : 0 ≤ highEnergyConstant m :=
  mul_nonneg (Nat.cast_nonneg _) (wordEnergyConstant_nonneg m)

theorem transportDerivativePairing_bound (m : ℕ) (hm : 4 ≤ m)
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
theorem selfConvectionDerivativePairing_bound (m : ℕ) (hm : 4 ≤ m)
    (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hup : ∀ p n, u (p + shift 1 n) = u p)
    (hdu : ∀ p, PhysicalStress.divergence u p = 0) :
    |transportDerivativePairing m u u hu hu hup hup| ≤
      highEnergyConstant m * ‖planarSobolev m u hu hup‖ ^ 3 := by
  convert transportDerivativePairing_bound m hm u u hu hu hup hup hdu hdu using 1
  ring

end FlowAnalysis.PhysicalHighEnergy
