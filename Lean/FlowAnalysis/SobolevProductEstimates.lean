module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevProduct
public import FlowAnalysis.SobolevScale

@[expose] public section

/-!
# Actual Sobolev product and convection bounds with explicit derivative loss

The estimates start with genuine pointwise products of smooth quotient
fields. The actual Leibniz rule and L² product estimate control derivative
words, and the proved Fourier derivative-energy bound yields their H^m
norm. The final transport is identified with the actual physical Frechet
derivative before the Leray contraction is applied.
-/

noncomputable section

namespace FlowAnalysis.SobolevProductEstimates

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open SobolevLens CoreTransportSobolev PhysicalQuadratic SobolevProduct SobolevScale
open PhysicalStress Periodization

abbrev Plane := ℝ × ℝ

theorem derivativeWord_componentProduct_L2_norm_le (u v : SmoothVector) (j : Fin 2)
    (js : List (Fin 2)) :
    ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) js)‖ ≤
      embeddingConstant * (4 * Real.pi) ^ js.length *
        ‖ofSmoothVector (js.length + 2) u‖ * ‖ofSmoothVector js.length v‖ := by
  have hC := embeddingConstant_nonneg
  induction js generalizing u v with
  | nil =>
    change ‖vectorL2 (componentProduct u v j)‖ ≤
      embeddingConstant * (4 * Real.pi) ^ 0 * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 0 v‖
    simpa only [pow_zero, mul_one, norm_ofSmoothVector_zero]
      using componentProduct_L2_norm_le u v j
  | cons i js ih =>
    rw [vectorDerivativeWord_cons, coordinateDerivative_componentProduct,
      vectorDerivativeWord_add, vectorL2_add]
    calc
      _ ≤ ‖vectorL2 (vectorDerivativeWord
          (componentProduct (vectorDerivativeWord u [i]) v j) js)‖ +
          ‖vectorL2 (vectorDerivativeWord
          (componentProduct u (vectorDerivativeWord v [i]) j) js)‖ := norm_add_le _ _
      _ ≤ embeddingConstant * (4 * Real.pi) ^ js.length *
          ‖ofSmoothVector (js.length + 2) (vectorDerivativeWord u [i])‖ *
          ‖ofSmoothVector js.length v‖ +
          embeddingConstant * (4 * Real.pi) ^ js.length *
          ‖ofSmoothVector (js.length + 2) u‖ *
          ‖ofSmoothVector js.length (vectorDerivativeWord v [i])‖ :=
        add_le_add (ih _ _) (ih _ _)
      _ ≤ embeddingConstant * (4 * Real.pi) ^ js.length *
          ((2 * Real.pi) * ‖ofSmoothVector (js.length + 2 + 1) u‖) *
          ‖ofSmoothVector (js.length + 1) v‖ +
          embeddingConstant * (4 * Real.pi) ^ js.length *
          ‖ofSmoothVector (js.length + 2 + 1) u‖ *
          ((2 * Real.pi) * ‖ofSmoothVector (js.length + 1) v‖) := by
        apply add_le_add
        · gcongr
          · exact norm_coordinateDerivative_le (js.length + 2) u i
          · exact norm_ofSmoothVector_mono (by omega) v
        · gcongr
          · exact norm_ofSmoothVector_mono (by omega) u
          · exact norm_coordinateDerivative_le js.length v i
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

/-- Transport the word length once, before comparing dependent Sobolev
norm types. This avoids rewriting inside the norm implementation. -/
theorem derivativeWord_componentProduct_L2_norm_le_of_length (u v : SmoothVector)
    (j : Fin 2) (js : List (Fin 2)) (n : ℕ) (hn : js.length = n) :
    ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) js)‖ ≤
      embeddingConstant * (4 * Real.pi) ^ n *
        ‖ofSmoothVector (n + 2) u‖ * ‖ofSmoothVector n v‖ := by
  subst n
  exact derivativeWord_componentProduct_L2_norm_le u v j js

theorem norm_sq_le_three_derivatives (m : ℕ) (u : SmoothVector) :
    ‖ofSmoothVector m u‖ ^ 2 ≤ (3 : ℝ) ^ m *
      (‖vectorL2 u‖ ^ 2 + ‖vectorL2 (vectorDerivativeWord u (List.replicate m 0))‖ ^ 2 +
        ‖vectorL2 (vectorDerivativeWord u (List.replicate m 1))‖ ^ 2) := by
  apply FourierSobolevEnergy.norm_sq_le m (ofSmoothVector m u)
    (vectorL2 (vectorDerivativeWord u (List.replicate m 0)))
    (vectorL2 (vectorDerivativeWord u (List.replicate m 1)))
  · intro k
    apply PiLp.ext
    intro i
    rw [vectorL2_derivativeWord_fourier]
    simp only [List.map_replicate, List.prod_replicate, PiLp.smul_apply, smul_eq_mul]
    rfl
  · intro k
    apply PiLp.ext
    intro i
    rw [vectorL2_derivativeWord_fourier]
    simp only [List.map_replicate, List.prod_replicate, PiLp.smul_apply, smul_eq_mul]
    rfl

/-- A deliberately nonoptimal, finite constant in the physical product estimate. -/
def productConstant (m : ℕ) : ℝ := (3 : ℝ) ^ (m + 1) * embeddingConstant * (4 * Real.pi) ^ m

theorem productConstant_nonneg (m : ℕ) : 0 ≤ productConstant m := by
  unfold productConstant
  exact mul_nonneg (mul_nonneg (by positivity) embeddingConstant_nonneg) (by positivity)

theorem norm_componentProduct_le (m : ℕ) (u v : SmoothVector) (j : Fin 2) :
    ‖ofSmoothVector m (componentProduct u v j)‖ ≤
      productConstant m * ‖ofSmoothVector (m + 2) u‖ * ‖ofSmoothVector m v‖ := by
  let D := embeddingConstant * (4 * Real.pi) ^ m *
    ‖ofSmoothVector (m + 2) u‖ * ‖ofSmoothVector m v‖
  have hC := embeddingConstant_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp : 1 ≤ (4 * Real.pi) ^ m := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hb : ‖vectorL2 (componentProduct u v j)‖ ≤ D := by
    calc
      _ ≤ embeddingConstant * ‖ofSmoothVector 2 u‖ * ‖vectorL2 v‖ :=
        componentProduct_L2_norm_le u v j
      _ ≤ embeddingConstant * ‖ofSmoothVector (m + 2) u‖ * ‖ofSmoothVector m v‖ := by
        rw [← norm_ofSmoothVector_zero v]
        gcongr
        · exact norm_ofSmoothVector_mono (by omega) u
        · exact norm_ofSmoothVector_mono (by omega) v
      _ ≤ (4 * Real.pi) ^ m *
          (embeddingConstant * ‖ofSmoothVector (m + 2) u‖ * ‖ofSmoothVector m v‖) :=
        le_mul_of_one_le_left (by positivity) hp
      _ = D := by dsimp [D]; ring
  have h₀ : ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) (List.replicate m 0))‖ ≤ D := by
    exact derivativeWord_componentProduct_L2_norm_le_of_length u v j
      (List.replicate m 0) m (List.length_replicate ..)
  have h₁ : ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) (List.replicate m 1))‖ ≤ D := by
    exact derivativeWord_componentProduct_L2_norm_le_of_length u v j
      (List.replicate m 1) m (List.length_replicate ..)
  have hs : ‖ofSmoothVector m (componentProduct u v j)‖ ^ 2 ≤ (3 : ℝ) ^ (m + 1) * D ^ 2 := by
    calc
      _ ≤ (3 : ℝ) ^ m * (‖vectorL2 (componentProduct u v j)‖ ^ 2 +
          ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) (List.replicate m 0))‖ ^ 2 +
          ‖vectorL2 (vectorDerivativeWord (componentProduct u v j) (List.replicate m 1))‖ ^ 2) :=
        norm_sq_le_three_derivatives m _
      _ ≤ (3 : ℝ) ^ m * (D ^ 2 + D ^ 2 + D ^ 2) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hP : 1 ≤ (3 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have hPP : (3 : ℝ) ^ (m + 1) ≤ ((3 : ℝ) ^ (m + 1)) ^ 2 := by nlinarith
  have hbound : ‖ofSmoothVector m (componentProduct u v j)‖ ≤ (3 : ℝ) ^ (m + 1) * D := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hD)).mp
    calc
      _ ≤ (3 : ℝ) ^ (m + 1) * D ^ 2 := hs
      _ ≤ ((3 : ℝ) ^ (m + 1)) ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right hPP (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  simpa only [D, productConstant, mul_assoc] using hbound

theorem ofSmoothVector_vectorAdd (m : ℕ) (u v : SmoothVector) :
    ofSmoothVector m (vectorAdd u v) = ofSmoothVector m u + ofSmoothVector m v :=
  Subtype.ext (vectorL2_add u v)

/-- Coordinate formula for actual transport on the smooth quotient domain. -/
def quotientTransport (u v : SmoothVector) : SmoothVector :=
  vectorAdd (componentProduct u (vectorDerivativeWord v [0]) 0)
    (componentProduct u (vectorDerivativeWord v [1]) 1)

def transportConstant (m : ℕ) : ℝ := 4 * Real.pi * productConstant m

theorem transportConstant_nonneg (m : ℕ) : 0 ≤ transportConstant m :=
  mul_nonneg (by positivity) (productConstant_nonneg m)

theorem norm_quotientTransport_le (m : ℕ) (u v : SmoothVector) :
    ‖ofSmoothVector m (quotientTransport u v)‖ ≤
      transportConstant m * ‖ofSmoothVector (m + 2) u‖ * ‖ofSmoothVector (m + 1) v‖ := by
  have hP := productConstant_nonneg m
  rw [quotientTransport, ofSmoothVector_vectorAdd]
  calc
    _ ≤ ‖ofSmoothVector m (componentProduct u (vectorDerivativeWord v [0]) 0)‖ +
        ‖ofSmoothVector m (componentProduct u (vectorDerivativeWord v [1]) 1)‖ := norm_add_le _ _
    _ ≤ productConstant m * ‖ofSmoothVector (m + 2) u‖ *
        ‖ofSmoothVector m (vectorDerivativeWord v [0])‖ +
        productConstant m * ‖ofSmoothVector (m + 2) u‖ *
        ‖ofSmoothVector m (vectorDerivativeWord v [1])‖ :=
      add_le_add (norm_componentProduct_le m _ _ _) (norm_componentProduct_le m _ _ _)
    _ ≤ productConstant m * ‖ofSmoothVector (m + 2) u‖ *
        ((2 * Real.pi) * ‖ofSmoothVector (m + 1) v‖) +
        productConstant m * ‖ofSmoothVector (m + 2) u‖ *
        ((2 * Real.pi) * ‖ofSmoothVector (m + 1) v‖) := by
      gcongr
      · exact norm_coordinateDerivative_le m v 0
      · exact norm_coordinateDerivative_le m v 1
    _ = _ := by unfold transportConstant; ring

/-- The quotient coordinate formula equals the independently defined
physical Frechet transport after actual quotient descent. -/
theorem ofPeriodicPlanar_transport (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ofPeriodicPlanar (transport U v) (transport_contDiff hU hv) (transport_periodic hUp hvp) =
      quotientTransport (ofPeriodicPlanar U hU hUp) (ofPeriodicPlanar v hv hvp) := by
  funext i
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  fin_cases i
  · change ((transport U v p).1 : ℂ) =
      ((U p).1 : ℂ) * fderiv ℝ (fun x => ((v x).1 : ℂ)) p (1, 0) +
      ((U p).2 : ℂ) * fderiv ℝ (fun x => ((v x).1 : ℂ)) p (0, 1)
    rw [TorusSolenoidal.fderiv_complexify (hv.fst.differentiable (by simp) p),
      TorusSolenoidal.fderiv_complexify (hv.fst.differentiable (by simp) p),
      transport_first (hv.differentiable (by simp) p)]
    simp only [directional, Complex.ofReal_add, Complex.ofReal_mul]
  · change ((transport U v p).2 : ℂ) =
      ((U p).1 : ℂ) * fderiv ℝ (fun x => ((v x).2 : ℂ)) p (1, 0) +
      ((U p).2 : ℂ) * fderiv ℝ (fun x => ((v x).2 : ℂ)) p (0, 1)
    rw [TorusSolenoidal.fderiv_complexify (hv.snd.differentiable (by simp) p),
      TorusSolenoidal.fderiv_complexify (hv.snd.differentiable (by simp) p),
      transport_second (hv.differentiable (by simp) p)]
    simp only [directional, Complex.ofReal_add, Complex.ofReal_mul]

theorem norm_projectedTransport_le (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ‖projectedTransport m U v hU hv hUp hvp‖ ≤
      transportConstant m * ‖planarSobolev (m + 2) U hU hUp‖ *
        ‖planarSobolev (m + 2) v hv hvp‖ := by
  have hC := transportConstant_nonneg m
  calc
    _ ≤ ‖planarSobolev m (transport U v)
        (transport_contDiff hU hv) (transport_periodic hUp hvp)‖ := projection_norm_le _ _
    _ = ‖ofSmoothVector m (quotientTransport
        (ofPeriodicPlanar U hU hUp) (ofPeriodicPlanar v hv hvp))‖ := by
      unfold planarSobolev
      rw [ofPeriodicPlanar_transport U v hU hv hUp hvp]
    _ ≤ transportConstant m * ‖ofSmoothVector (m + 2) (ofPeriodicPlanar U hU hUp)‖ *
        ‖ofSmoothVector (m + 1) (ofPeriodicPlanar v hv hvp)‖ :=
      norm_quotientTransport_le m _ _
    _ ≤ _ := by
      change _ ≤ transportConstant m * ‖ofSmoothVector (m + 2) (ofPeriodicPlanar U hU hUp)‖ *
        ‖ofSmoothVector (m + 2) (ofPeriodicPlanar v hv hvp)‖
      gcongr
      exact norm_ofSmoothVector_mono (by omega) _

theorem norm_selfConvection_le (m : ℕ) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p n, u (p + shift 1 n) = u p) :
    ‖selfConvection m u hu hp‖ ≤
      transportConstant m * ‖planarSobolev (m + 2) u hu hp‖ ^ 2 := by
  simpa only [selfConvection, pow_two, mul_assoc] using norm_projectedTransport_le m u u hu hu hp hp

theorem norm_projectedMixed_le (m : ℕ) (U v : Plane → Plane)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hUp : ∀ p n, U (p + shift 1 n) = U p)
    (hvp : ∀ p n, v (p + shift 1 n) = v p) :
    ‖projectedMixed m U v hU hv hUp hvp‖ ≤
      (2 * transportConstant m) * ‖planarSobolev (m + 2) U hU hUp‖ *
        ‖planarSobolev (m + 2) v hv hvp‖ := by
  rw [projectedMixed_eq_transport_add m U v hU hv hUp hvp]
  calc
    _ ≤ ‖projectedTransport m U v hU hv hUp hvp‖ +
        ‖projectedTransport m v U hv hU hvp hUp‖ := norm_add_le _ _
    _ ≤ transportConstant m * ‖planarSobolev (m + 2) U hU hUp‖ *
        ‖planarSobolev (m + 2) v hv hvp‖ +
        transportConstant m * ‖planarSobolev (m + 2) v hv hvp‖ *
        ‖planarSobolev (m + 2) U hU hUp‖ :=
      add_le_add (norm_projectedTransport_le m U v hU hv hUp hvp)
        (norm_projectedTransport_le m v U hv hU hvp hUp)
    _ = _ := by ring

end FlowAnalysis.SobolevProductEstimates
