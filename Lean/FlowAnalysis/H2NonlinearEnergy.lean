module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalHighEnergy
public import FlowAnalysis.SobolevH1Product

@[expose] public section

/-!
# The actual H2 nonlinear energy estimate

At derivative order two each nonleading transport split has one factor with
at most one derivative and the other with at most two. The proved H1 × H1
product estimate bounds the commutator by H2 times H3. Leading transport
cancels in the genuine physical pairing, giving |B_2(u)| ≤ C ‖u‖H2² ‖u‖H3.
This is the endpoint estimate needed to begin the high-order bootstrap from
the two-dimensional enstrophy bound.
-/

noncomputable section

namespace FlowAnalysis.H2NonlinearEnergy

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open PhysicalStress Periodization CoreTransportSobolev TorusSolenoidal
open PhysicalEnergy DerivativeEnergyCancellation SobolevScale SobolevProduct
open SobolevProductSplits SobolevProductEstimates PeriodicSobolev SobolevDerivativeBounds
open PhysicalHighEnergy

abbrev Plane := ℝ × ℝ

def splitConstant : ℝ :=
  SobolevH1Product.productConstant * derivativeFactor 2 * derivativeFactor 3

theorem splitConstant_nonneg : 0 ≤ splitConstant :=
  mul_nonneg (mul_nonneg SobolevH1Product.productConstant_nonneg (derivativeFactor_nonneg 2))
    (derivativeFactor_nonneg 3)

theorem nonleading_product_norm_le (u : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) (hjs : js.length ≤ 2)
    (lr : List (Fin 2) × List (Fin 2)) (hlr : lr ∈ nonleadingSplits js) :
    ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
      (vectorDerivativeWord (vectorDerivativeWord u [j]) lr.2) j)‖ ≤
      splitConstant * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 3 u‖ := by
  have hlen := nonleadingSplits_lengths js lr hlr
  have hleft := nonleadingSplits_left_pos js lr hlr
  have hl : 1 + lr.1.length ≤ 3 := by omega
  have hr : 1 + (j :: lr.2).length ≤ 3 := by simp only [List.length_cons]; omega
  have hsmall : 1 + lr.1.length ≤ 2 ∨ 1 + (j :: lr.2).length ≤ 2 := by
    simp only [List.length_cons]
    omega
  have hP := SobolevH1Product.productConstant_nonneg
  have hD2 := derivativeFactor_nonneg 2
  have hD3 := derivativeFactor_nonneg 3
  change ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
    (vectorDerivativeWord u (j :: lr.2)) j)‖ ≤ _
  rcases hsmall with hlow | hlow
  · have hU := norm_word_le_order 2 1 u lr.1 hlow
    have hV := norm_word_le_order 3 1 u (j :: lr.2) hr
    calc
      _ ≤ SobolevH1Product.productConstant *
          ‖ofSmoothVector 1 (vectorDerivativeWord u lr.1)‖ *
          ‖ofSmoothVector 1 (vectorDerivativeWord u (j :: lr.2))‖ :=
        SobolevH1Product.componentProduct_L2_norm_le _ _ j
      _ ≤ SobolevH1Product.productConstant *
          (derivativeFactor 2 * ‖ofSmoothVector 2 u‖) *
          (derivativeFactor 3 * ‖ofSmoothVector 3 u‖) := by gcongr
      _ = _ := by unfold splitConstant; ring
  · have hU := norm_word_le_order 3 1 u lr.1 hl
    have hV := norm_word_le_order 2 1 u (j :: lr.2) hlow
    calc
      _ ≤ SobolevH1Product.productConstant *
          ‖ofSmoothVector 1 (vectorDerivativeWord u lr.1)‖ *
          ‖ofSmoothVector 1 (vectorDerivativeWord u (j :: lr.2))‖ :=
        SobolevH1Product.componentProduct_L2_norm_le _ _ j
      _ ≤ SobolevH1Product.productConstant *
          (derivativeFactor 3 * ‖ofSmoothVector 3 u‖) *
          (derivativeFactor 2 * ‖ofSmoothVector 2 u‖) := by gcongr
      _ = _ := by unfold splitConstant; ring

def commutatorConstant : ℝ := 8 * splitConstant

theorem commutatorConstant_nonneg : 0 ≤ commutatorConstant :=
  mul_nonneg (by norm_num) splitConstant_nonneg

theorem component_commutator_norm_le (u : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) (hjs : js.length ≤ 2) :
    ‖componentCommutator u (vectorDerivativeWord u [j]) j js‖ ≤
      (4 * splitConstant) * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 3 u‖ := by
  rw [componentCommutator_eq_nonleading]
  have hcard : ((nonleadingSplits js).length : ℝ) ≤ 4 := by
    have h := (nonleadingSplits_length_le js).trans
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hjs)
    exact_mod_cast h
  calc
    _ ≤ ((nonleadingSplits js).length : ℝ) *
        (splitConstant * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 3 u‖) :=
      norm_list_sum_le_length _ _ _ (fun lr hlr => nonleading_product_norm_le u j js hjs lr hlr)
    _ ≤ 4 * (splitConstant * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 3 u‖) :=
      mul_le_mul_of_nonneg_right hcard (by have := splitConstant_nonneg; positivity)
    _ = _ := by ring

theorem quotient_commutator_norm_le (u : SmoothVector) (js : List (Fin 2))
    (hjs : js.length ≤ 2) :
    ‖quotientCommutator u u js‖ ≤
      commutatorConstant * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 3 u‖ := by
  rw [quotientCommutator_eq_components]
  calc
    _ ≤ ‖componentCommutator u (vectorDerivativeWord u [0]) 0 js‖ +
        ‖componentCommutator u (vectorDerivativeWord u [1]) 1 js‖ := norm_add_le _ _
    _ ≤ (4 * splitConstant) * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 3 u‖ +
        (4 * splitConstant) * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 3 u‖ :=
      add_le_add (component_commutator_norm_le u 0 js hjs)
        (component_commutator_norm_le u 1 js hjs)
    _ = _ := by unfold commutatorConstant; ring

def wordEnergyConstant : ℝ := commutatorConstant * derivativeFactor 2

theorem wordEnergyConstant_nonneg : 0 ≤ wordEnergyConstant :=
  mul_nonneg commutatorConstant_nonneg (derivativeFactor_nonneg 2)

theorem projected_word_energy_le (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hd : ∀ p, divergence u p = 0) (js : List (Fin 2)) (hjs : js.length ≤ 2) :
    |(inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u u)
        (transport_contDiff hu hu) (transport_periodic hp hp)) js)))
      (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar u hu hp) js))).re| ≤
      wordEnergyConstant * ‖planarSobolev 2 u hu hp‖ ^ 2 * ‖planarSobolev 3 u hu hp‖ := by
  rw [projected_transport_word_pairing_eq_commutator u u hu hu hp hp hd hd js,
    transportCommutator_eq_quotient]
  have hc := quotient_commutator_norm_le (ofPeriodicPlanar u hu hp) js hjs
  have hw := norm_word_L2_le_order 2 (ofPeriodicPlanar u hu hp) js hjs
  have hC := commutatorConstant_nonneg
  have hD := derivativeFactor_nonneg 2
  calc
    _ ≤ ‖quotientCommutator (ofPeriodicPlanar u hu hp) (ofPeriodicPlanar u hu hp) js‖ *
        ‖vectorL2 (vectorDerivativeWord (ofPeriodicPlanar u hu hp) js)‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ (commutatorConstant * ‖planarSobolev 2 u hu hp‖ * ‖planarSobolev 3 u hu hp‖) *
        (derivativeFactor 2 * ‖planarSobolev 2 u hu hp‖) :=
      mul_le_mul hc hw (norm_nonneg _) (by positivity)
    _ = _ := by unfold wordEnergyConstant; ring

def energyConstant : ℝ := (Fintype.card (MultiIndex 2) : ℝ) * wordEnergyConstant

theorem energyConstant_nonneg : 0 ≤ energyConstant :=
  mul_nonneg (Nat.cast_nonneg _) wordEnergyConstant_nonneg

/-- The full genuine differentiated physical convection has the critical
H2 squared times H3 bound, with a fixed explicit finite constant. -/
theorem selfConvectionDerivativePairing_bound (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p)
    (hd : ∀ p, divergence u p = 0) :
    |transportDerivativePairing 2 u u hu hu hp hp| ≤
      energyConstant * ‖planarSobolev 2 u hu hp‖ ^ 2 * ‖planarSobolev 3 u hu hp‖ := by
  unfold transportDerivativePairing
  calc
    _ ≤ ∑ a : MultiIndex 2,
        |(inner ℂ (leray (vectorL2 (vectorDerivativeWord (ofPeriodicPlanar (transport u u)
          (transport_contDiff hu hu) (transport_periodic hp hp)) (coordinateIndices 2 a))))
          (derivativeField 2 (ofPeriodicPlanar u hu hp) a)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : MultiIndex 2,
        wordEnergyConstant * ‖planarSobolev 2 u hu hp‖ ^ 2 * ‖planarSobolev 3 u hu hp‖ := by
      apply Finset.sum_le_sum
      intro a _
      exact projected_word_energy_le u hu hp hd (coordinateIndices 2 a)
        (coordinateIndices_length_le 2 a)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold energyConstant
      ring

end FlowAnalysis.H2NonlinearEnergy
