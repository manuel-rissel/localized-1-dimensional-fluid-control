module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevProductEstimates

@[expose] public section

/-!
# A genuine derivative-loss bound for fixed smooth-background convection

The symmetric physical L² product estimate is propagated through actual
Leibniz derivatives. This places the high norm on either factor, so both
terms of mixed convection are bounded with only one derivative lost in the
variable field. The fixed background uses a finite H^(m+3) norm.
-/

noncomputable section

namespace FlowAnalysis.SobolevBackgroundProduct

open TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open CoreTransportSobolev PhysicalQuadratic SobolevProduct SobolevProductEstimates SobolevScale
open PhysicalStress Periodization

abbrev Plane := ℝ × ℝ

theorem derivativeWord_componentProduct_L2_norm_le_swap (u v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) :
    ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) js)‖ ≤
      (2 * embeddingConstant) * (4 * Real.pi) ^ js.length *
        ‖ofSmoothVector (js.length + 2) v‖ * ‖ofSmoothVector js.length u‖ := by
  have hC := embeddingConstant_nonneg
  induction js generalizing u v with
  | nil =>
    change ‖vectorL2 (componentProduct u v j)‖ ≤
      (2 * embeddingConstant) * (4 * Real.pi) ^ 0 *
        ‖ofSmoothVector 2 v‖ * ‖ofSmoothVector 0 u‖
    simpa only [pow_zero, mul_one, norm_ofSmoothVector_zero]
      using componentProduct_L2_norm_le_swap u v j
  | cons i js ih =>
    rw [vectorDerivativeWord_cons, coordinateDerivative_componentProduct,
      vectorDerivativeWord_add, vectorL2_add]
    calc
      _ ≤ ‖vectorL2 (vectorDerivativeWord
          (componentProduct (vectorDerivativeWord u [i]) v j) js)‖ +
          ‖vectorL2 (vectorDerivativeWord
          (componentProduct u (vectorDerivativeWord v [i]) j) js)‖ := norm_add_le _ _
      _ ≤ (2 * embeddingConstant) * (4 * Real.pi) ^ js.length *
          ‖ofSmoothVector (js.length + 2) v‖ *
          ‖ofSmoothVector js.length (vectorDerivativeWord u [i])‖ +
          (2 * embeddingConstant) * (4 * Real.pi) ^ js.length *
          ‖ofSmoothVector (js.length + 2) (vectorDerivativeWord v [i])‖ *
          ‖ofSmoothVector js.length u‖ := add_le_add (ih _ _) (ih _ _)
      _ ≤ (2 * embeddingConstant) * (4 * Real.pi) ^ js.length *
          ‖ofSmoothVector (js.length + 2 + 1) v‖ *
          ((2 * Real.pi) * ‖ofSmoothVector (js.length + 1) u‖) +
          (2 * embeddingConstant) * (4 * Real.pi) ^ js.length *
          ((2 * Real.pi) * ‖ofSmoothVector (js.length + 2 + 1) v‖) *
          ‖ofSmoothVector (js.length + 1) u‖ := by
        apply add_le_add
        · gcongr
          · exact norm_ofSmoothVector_mono (by omega) v
          · exact norm_coordinateDerivative_le js.length u i
        · gcongr
          · exact norm_coordinateDerivative_le (js.length + 2) v i
          · exact norm_ofSmoothVector_mono (by omega) u
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

theorem derivativeWord_componentProduct_L2_norm_le_swap_of_length (u v : SmoothVector)
    (j : Fin 2) (js : List (Fin 2)) (n : ℕ) (hn : js.length = n) :
    ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) js)‖ ≤
      (2 * embeddingConstant) * (4 * Real.pi) ^ n *
        ‖ofSmoothVector (n + 2) v‖ * ‖ofSmoothVector n u‖ := by
  subst n
  exact derivativeWord_componentProduct_L2_norm_le_swap u v j js

theorem norm_le_of_three_derivative_bounds (m : ℕ) (w : SmoothVector) {D : ℝ}
    (hD : 0 ≤ D) (hb : ‖vectorL2 w‖ ≤ D)
    (h₀ : ‖vectorL2 (vectorDerivativeWord w (List.replicate m 0))‖ ≤ D)
    (h₁ : ‖vectorL2 (vectorDerivativeWord w (List.replicate m 1))‖ ≤ D) :
    ‖ofSmoothVector m w‖ ≤ (3 : ℝ) ^ (m + 1) * D := by
  have hs : ‖ofSmoothVector m w‖ ^ 2 ≤ (3 : ℝ) ^ (m + 1) * D ^ 2 := by
    calc
      _ ≤ (3 : ℝ) ^ m * (‖vectorL2 w‖ ^ 2 +
          ‖vectorL2 (vectorDerivativeWord w (List.replicate m 0))‖ ^ 2 +
          ‖vectorL2 (vectorDerivativeWord w (List.replicate m 1))‖ ^ 2) :=
        norm_sq_le_three_derivatives m w
      _ ≤ (3 : ℝ) ^ m * (D ^ 2 + D ^ 2 + D ^ 2) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hP : 1 ≤ (3 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have hPP : (3 : ℝ) ^ (m + 1) ≤ ((3 : ℝ) ^ (m + 1)) ^ 2 := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hD)).mp
  calc
    _ ≤ (3 : ℝ) ^ (m + 1) * D ^ 2 := hs
    _ ≤ ((3 : ℝ) ^ (m + 1)) ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right hPP (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

theorem norm_componentProduct_le_swap (m : ℕ) (u v : SmoothVector) (j : Fin 2) :
    ‖ofSmoothVector m (componentProduct u v j)‖ ≤
      (2 * productConstant m) * ‖ofSmoothVector (m + 2) v‖ * ‖ofSmoothVector m u‖ := by
  let D := (2 * embeddingConstant) * (4 * Real.pi) ^ m *
    ‖ofSmoothVector (m + 2) v‖ * ‖ofSmoothVector m u‖
  have hC := embeddingConstant_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp : 1 ≤ (4 * Real.pi) ^ m := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hb : ‖vectorL2 (componentProduct u v j)‖ ≤ D := by
    calc
      _ ≤ (2 * embeddingConstant) * ‖ofSmoothVector 2 v‖ * ‖vectorL2 u‖ :=
        componentProduct_L2_norm_le_swap u v j
      _ ≤ (2 * embeddingConstant) * ‖ofSmoothVector (m + 2) v‖ * ‖ofSmoothVector m u‖ := by
        rw [← norm_ofSmoothVector_zero u]
        gcongr
        · exact norm_ofSmoothVector_mono (by omega) v
        · exact norm_ofSmoothVector_mono (by omega) u
      _ ≤ (4 * Real.pi) ^ m *
          ((2 * embeddingConstant) * ‖ofSmoothVector (m + 2) v‖ * ‖ofSmoothVector m u‖) :=
        le_mul_of_one_le_left (by positivity) hp
      _ = D := by dsimp [D]; ring
  have h₀ : ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) (List.replicate m 0))‖ ≤ D :=
    derivativeWord_componentProduct_L2_norm_le_swap_of_length u v j
      (List.replicate m 0) m (List.length_replicate ..)
  have h₁ : ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) (List.replicate m 1))‖ ≤ D :=
    derivativeWord_componentProduct_L2_norm_le_swap_of_length u v j
      (List.replicate m 1) m (List.length_replicate ..)
  have h := norm_le_of_three_derivative_bounds m (componentProduct u v j) hD hb h₀ h₁
  have heq : (3 : ℝ) ^ (m + 1) * D =
      (2 * productConstant m) * ‖ofSmoothVector (m + 2) v‖ * ‖ofSmoothVector m u‖ := by
    unfold D productConstant
    ring
  exact heq ▸ h

theorem norm_quotientTransport_le_swap (m : ℕ) (u v : SmoothVector) :
    ‖ofSmoothVector m (quotientTransport u v)‖ ≤
      (2 * transportConstant m) * ‖ofSmoothVector (m + 3) v‖ * ‖ofSmoothVector m u‖ := by
  have hP := productConstant_nonneg m
  rw [quotientTransport, ofSmoothVector_vectorAdd]
  calc
    _ ≤ ‖ofSmoothVector m (componentProduct u (vectorDerivativeWord v [0]) 0)‖ +
        ‖ofSmoothVector m (componentProduct u (vectorDerivativeWord v [1]) 1)‖ := norm_add_le _ _
    _ ≤ (2 * productConstant m) * ‖ofSmoothVector (m + 2) (vectorDerivativeWord v [0])‖ *
        ‖ofSmoothVector m u‖ +
        (2 * productConstant m) * ‖ofSmoothVector (m + 2) (vectorDerivativeWord v [1])‖ *
        ‖ofSmoothVector m u‖ :=
      add_le_add (norm_componentProduct_le_swap m _ _ _) (norm_componentProduct_le_swap m _ _ _)
    _ ≤ (2 * productConstant m) * ((2 * Real.pi) * ‖ofSmoothVector (m + 3) v‖) *
        ‖ofSmoothVector m u‖ +
        (2 * productConstant m) * ((2 * Real.pi) * ‖ofSmoothVector (m + 3) v‖) *
        ‖ofSmoothVector m u‖ := by
      gcongr
      · exact norm_coordinateDerivative_le (m + 2) v 0
      · exact norm_coordinateDerivative_le (m + 2) v 1
    _ = _ := by unfold transportConstant; ring

theorem norm_projectedTransport_le_quotient (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ‖projectedTransport m U v hU hv hUp hvp‖ ≤
      ‖ofSmoothVector m (quotientTransport
        (ofPeriodicPlanar U hU hUp) (ofPeriodicPlanar v hv hvp))‖ := by
  calc
    _ ≤ ‖planarSobolev m (transport U v)
        (transport_contDiff hU hv) (transport_periodic hUp hvp)‖ := projection_norm_le _ _
    _ = _ := by unfold planarSobolev; rw [ofPeriodicPlanar_transport U v hU hv hUp hvp]

/-- For a fixed actual smooth background, mixed convection loses just one
derivative of the variable field. The background norm is explicit. -/
theorem norm_projectedMixed_background_le (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ‖projectedMixed m U v hU hv hUp hvp‖ ≤
      (3 * transportConstant m) * ‖planarSobolev (m + 3) U hU hUp‖ *
        ‖planarSobolev (m + 1) v hv hvp‖ := by
  let uS := ofPeriodicPlanar U hU hUp
  let vS := ofPeriodicPlanar v hv hvp
  have hC := transportConstant_nonneg m
  rw [projectedMixed_eq_transport_add m U v hU hv hUp hvp]
  calc
    _ ≤ ‖projectedTransport m U v hU hv hUp hvp‖ +
        ‖projectedTransport m v U hv hU hvp hUp‖ := norm_add_le _ _
    _ ≤ ‖ofSmoothVector m (quotientTransport uS vS)‖ +
        ‖ofSmoothVector m (quotientTransport vS uS)‖ :=
      add_le_add (norm_projectedTransport_le_quotient m U v hU hv hUp hvp)
        (norm_projectedTransport_le_quotient m v U hv hU hvp hUp)
    _ ≤ transportConstant m * ‖ofSmoothVector (m + 2) uS‖ * ‖ofSmoothVector (m + 1) vS‖ +
        (2 * transportConstant m) * ‖ofSmoothVector (m + 3) uS‖ * ‖ofSmoothVector m vS‖ :=
      add_le_add (norm_quotientTransport_le m uS vS) (norm_quotientTransport_le_swap m vS uS)
    _ ≤ transportConstant m * ‖ofSmoothVector (m + 3) uS‖ * ‖ofSmoothVector (m + 1) vS‖ +
        (2 * transportConstant m) * ‖ofSmoothVector (m + 3) uS‖ * ‖ofSmoothVector (m + 1) vS‖ := by
      gcongr
      · exact norm_ofSmoothVector_mono (by omega) uS
      · exact norm_ofSmoothVector_mono (by omega) vS
    _ = _ := by change _ = (3 * transportConstant m) *
        ‖ofSmoothVector (m + 3) uS‖ * ‖ofSmoothVector (m + 1) vS‖; ring

end FlowAnalysis.SobolevBackgroundProduct
