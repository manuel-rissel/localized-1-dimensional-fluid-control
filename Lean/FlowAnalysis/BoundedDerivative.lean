module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevScale
public import FlowAnalysis.PhysicalQuadratic

@[expose] public section

/-!
# Genuine bounded derivative maps from H^n to L²

A coordinate word of length at most n defines a bounded map from the actual
Fourier Sobolev space H^n to the genuine torus L² space. Its output is formed
by the actual inverse Fourier isometry, with square summability proved from
the weighted coefficient bound. On smooth fields this operator is proved
equal to the already defined physical derivative word. It commutes with the
actual Leray projector and carries genuine H^n time derivatives to genuine
L² derivatives. No derivative is asserted bounded on the same Sobolev order.
-/

noncomputable section

namespace FlowAnalysis.BoundedDerivative

open FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev SobolevLens
open SobolevScale TorusDerivatives CoreTransportSobolev PhysicalQuadratic ViscousProfiles
open PhysicalStress Periodization PeriodicSobolev
open scoped ENNReal

abbrev Plane := ℝ × ℝ

theorem word_coefficient_norm_le (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) (k : Frequency) :
    ‖(js.map (symbol k)).prod • fourier u.val k‖ ≤
      (2 * Real.pi) ^ js.length * ‖weighted (n : ℝ) u k‖ := by
  rw [norm_smul, weighted_apply, weighted_coefficient_norm]
  calc
    _ ≤ ((2 * Real.pi) ^ js.length * sobolevWeight (js.length : ℝ) k) *
        ‖fourier u.val k‖ := mul_le_mul_of_nonneg_right (wordSymbol_norm_le k js) (norm_nonneg _)
    _ ≤ ((2 * Real.pi) ^ js.length * sobolevWeight (n : ℝ) k) *
        ‖fourier u.val k‖ := by
      gcongr
      exact sobolevWeight_mono (by exact_mod_cast hlen) k
    _ = _ := by ring

theorem word_coefficients_memℓp (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) :
    Memℓp (fun k => (js.map (symbol k)).prod • fourier u.val k) (2 : ENNReal) := by
  let v : FourierL2 := ((2 * Real.pi) ^ js.length) • weighted (n : ℝ) u
  have hC : 0 ≤ (2 * Real.pi) ^ js.length := by positivity
  have hv (k : Frequency) :
      ‖(js.map (symbol k)).prod • fourier u.val k‖ ≤ ‖v k‖ := by
    change _ ≤ ‖((2 * Real.pi) ^ js.length) • weighted (n : ℝ) u k‖
    rw [norm_smul ((2 * Real.pi) ^ js.length : ℝ) (weighted (n : ℝ) u k),
      Real.norm_eq_abs, abs_of_nonneg hC]
    exact word_coefficient_norm_le n js hlen u k
  apply memℓp_gen
  exact Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => Real.rpow_le_rpow (norm_nonneg _) (hv k) (by norm_num))
    ((lp.memℓp v).summable (by norm_num))

def wordCoefficients (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) : FourierL2 :=
  ⟨fun k => (js.map (symbol k)).prod • fourier u.val k,
    word_coefficients_memℓp n js hlen u⟩

theorem wordCoefficients_norm_le (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) :
    ‖wordCoefficients n js hlen u‖ ≤ (2 * Real.pi) ^ js.length * ‖u‖ := by
  have hC : 0 ≤ (2 * Real.pi) ^ js.length := by positivity
  have h : ‖wordCoefficients n js hlen u‖ ≤
      ‖((2 * Real.pi) ^ js.length) • weighted (n : ℝ) u‖ := by
    apply fourierL2_norm_le
    intro k
    change _ ≤ ‖((2 * Real.pi) ^ js.length) • weighted (n : ℝ) u k‖
    rw [norm_smul ((2 * Real.pi) ^ js.length : ℝ) (weighted (n : ℝ) u k),
      Real.norm_eq_abs, abs_of_nonneg hC]
    exact word_coefficient_norm_le n js hlen u k
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC,
    ← norm_eq_weighted] using h

/-- A linear map between genuine function spaces, not an alternate
definition of the Sobolev or L² spaces as Fourier sequences. -/
def wordDerivativeLinear (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n) :
    Sobolev (n : ℝ) →ₗ[ℂ] TorusL2 where
  toFun u := fourier.symm (wordCoefficients n js hlen u)
  map_add' u v := by
    apply fourier.injective
    simp only [map_add, fourier.apply_symm_apply]
    apply lp.ext
    funext k
    change (js.map (symbol k)).prod • fourier (u.val + v.val) k =
      (js.map (symbol k)).prod • fourier u.val k + (js.map (symbol k)).prod • fourier v.val k
    rw [map_add, lp.coeFn_add, Pi.add_apply, smul_add]
  map_smul' c u := by
    apply fourier.injective
    simp only [map_smul, fourier.apply_symm_apply]
    apply lp.ext
    funext k
    change (js.map (symbol k)).prod • fourier (c • u.val) k =
      c • ((js.map (symbol k)).prod • fourier u.val k)
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_smul, smul_smul, mul_comm]

theorem wordDerivativeLinear_norm_le (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) :
    ‖wordDerivativeLinear n js hlen u‖ ≤ (2 * Real.pi) ^ js.length * ‖u‖ := by
  change ‖fourier.symm (wordCoefficients n js hlen u)‖ ≤ _
  rw [fourier.symm.norm_map]
  exact wordCoefficients_norm_le n js hlen u

/-- A coordinate word consumes its stated Sobolev regularity. -/
def wordDerivative (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n) :
    Sobolev (n : ℝ) →L[ℂ] TorusL2 :=
  (wordDerivativeLinear n js hlen).mkContinuous ((2 * Real.pi) ^ js.length)
    (wordDerivativeLinear_norm_le n js hlen)

theorem wordDerivative_norm_le (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) :
    ‖wordDerivative n js hlen u‖ ≤ (2 * Real.pi) ^ js.length * ‖u‖ :=
  wordDerivativeLinear_norm_le n js hlen u

theorem wordDerivative_opNorm_le (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n) :
    ‖wordDerivative n js hlen‖ ≤ (2 * Real.pi) ^ js.length :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (wordDerivative_norm_le n js hlen)

theorem wordDerivative_fourier (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) (k : Frequency) :
    fourier (wordDerivative n js hlen u) k = (js.map (symbol k)).prod • fourier u.val k := by
  change fourier (fourier.symm (wordCoefficients n js hlen u)) k = _
  rw [fourier.apply_symm_apply]
  rfl

/-- On the smooth domain, the bounded operator equals the genuine physical
derivative already constructed before any Fourier calculation. -/
theorem wordDerivative_ofSmoothVector (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : SmoothVector) :
    wordDerivative n js hlen (ofSmoothVector n u) = vectorL2 (vectorDerivativeWord u js) := by
  apply fourier.injective
  apply lp.ext
  funext k
  rw [wordDerivative_fourier]
  exact (SobolevScale.vectorDerivativeWord_fourier u js k).symm

theorem wordDerivative_projection (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    (u : Sobolev (n : ℝ)) :
    wordDerivative n js hlen (projection (n : ℝ) u) = leray (wordDerivative n js hlen u) := by
  apply fourier.injective
  apply lp.ext
  funext k
  rw [wordDerivative_fourier, projection_underlying, fourier_leray, lerayL2_apply,
    fourier_leray, lerayL2_apply, wordDerivative_fourier]
  exact ((multiplier k).map_smul (js.map (symbol k)).prod (fourier u.val k)).symm

theorem wordDerivative_nil (n : ℕ) (u : Sobolev (n : ℝ)) :
    wordDerivative n [] (by simp) u = u.val := by
  apply fourier.injective
  apply lp.ext
  funext k
  rw [wordDerivative_fourier]
  simp only [List.map_nil, List.prod_nil, one_smul]

/-- A genuine H^n time derivative yields a genuine L² derivative after
the bounded spatial word map. The scalar parameter is real. -/
theorem hasDerivAt_wordDerivative (n : ℕ) (js : List (Fin 2)) (hlen : js.length ≤ n)
    {u : ℝ → Sobolev (n : ℝ)} {udot : Sobolev (n : ℝ)} {t : ℝ}
    (h : HasDerivAt u udot t) :
    HasDerivAt (fun s => wordDerivative n js hlen (u s)) (wordDerivative n js hlen udot) t :=
  ((wordDerivative n js hlen).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem coordinateIndices_length_le (n : ℕ) (a : MultiIndex n) :
    (coordinateIndices n a).length ≤ n := by
  simpa only [coordinateIndices, List.length_append, List.length_replicate] using a.property

/-- The bounded map for exactly the multiindices used by derivative energy. -/
def multiDerivative (n : ℕ) (a : MultiIndex n) : Sobolev (n : ℝ) →L[ℂ] TorusL2 :=
  wordDerivative n (coordinateIndices n a) (coordinateIndices_length_le n a)

theorem multiDerivative_ofSmoothVector (n : ℕ) (a : MultiIndex n) (u : SmoothVector) :
    multiDerivative n a (ofSmoothVector n u) = derivativeField n u a :=
  wordDerivative_ofSmoothVector n _ _ u

theorem multiDerivative_planarSobolev (n : ℕ) (a : MultiIndex n) (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hp : ∀ p k, u (p + shift 1 k) = u p) :
    multiDerivative n a (planarSobolev n u hu hp) =
      derivativeField n (ofPeriodicPlanar u hu hp) a := multiDerivative_ofSmoothVector n a _

theorem multiDerivative_projection (n : ℕ) (a : MultiIndex n) (u : Sobolev (n : ℝ)) :
    multiDerivative n a (projection (n : ℝ) u) = leray (multiDerivative n a u) :=
  wordDerivative_projection n _ _ u

theorem hasDerivAt_multiDerivative (n : ℕ) (a : MultiIndex n)
    {u : ℝ → Sobolev (n : ℝ)} {udot : Sobolev (n : ℝ)} {t : ℝ}
    (h : HasDerivAt u udot t) :
    HasDerivAt (fun s => multiDerivative n a (u s)) (multiDerivative n a udot) t :=
  hasDerivAt_wordDerivative n _ _ h

theorem hasDerivAt_derivativeField_of_planarSobolev (n : ℕ) (a : MultiIndex n)
    (u : ℝ → Plane → Plane) (hu : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (u s))
    (hp : ∀ s p k, u s (p + shift 1 k) = u s p) {udot : Sobolev (n : ℝ)} {t : ℝ}
    (h : HasDerivAt (fun s => planarSobolev n (u s) (hu s) (hp s)) udot t) :
    HasDerivAt (fun s => derivativeField n (ofPeriodicPlanar (u s) (hu s) (hp s)) a)
      (multiDerivative n a udot) t := by
  have hh := hasDerivAt_multiDerivative n a h
  have heq : (fun s => multiDerivative n a (planarSobolev n (u s) (hu s) (hp s))) =
      fun s => derivativeField n (ofPeriodicPlanar (u s) (hu s) (hp s)) a := by
    funext s
    exact multiDerivative_planarSobolev n a (u s) (hu s) (hp s)
  rw [heq] at hh
  exact hh

end FlowAnalysis.BoundedDerivative
