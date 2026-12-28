module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothSobolev
public import FlowAnalysis.AvailabilityIntegration
public import FlowAnalysis.SobolevTranslation

@[expose] public section

/-!
# Actual Sobolev-valued Bochner integrals and continuous representatives

The continuous-field inclusion into the genuine torus L² space is bounded
for normalized Haar measure.  Together with the injective bounded inclusion
of nonnegative Sobolev order, this identifies Sobolev-valued integrals by
their actual continuous-field representatives and pointwise integrals.
-/

noncomputable section

namespace FlowAnalysis.SobolevBochner

open Set MeasureTheory TorusFourier FourierLeray TorusSobolev TorusSmooth
open scoped ENNReal Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Normalized Haar measure makes the actual continuous-to-L² inclusion a
contraction from the uniform norm. -/
theorem ofContinuous_norm_le (f : C(Torus, Coefficient)) : ‖ofContinuous f‖ ≤ ‖f‖ := by
  have hs : ‖ofContinuous f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [ofContinuous_norm_sq]
    calc
      (∫ q : Torus, ‖f q‖ ^ 2) ≤ ∫ _q : Torus, ‖f‖ ^ 2 := by
        apply integral_mono
          ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _)
        intro q
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm q) 2
      _ = ‖f‖ ^ 2 := by simp
  nlinarith [norm_nonneg (ofContinuous f), norm_nonneg f]

/-- The real continuous linear map is the actual existing L² embedding. -/
def continuousToL2 : C(Torus, Coefficient) →L[ℝ] TorusL2 :=
  LocalTorusForcing.ofContinuousLinearMap.mkContinuous 1
    (fun f => by
      change ‖ofContinuous f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using ofContinuous_norm_le f)

@[simp] theorem continuousToL2_apply (f : C(Torus, Coefficient)) :
    continuousToL2 f = ofContinuous f := rfl

theorem continuousToL2_opNorm_le : ‖continuousToL2‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [continuousToL2_apply, one_mul] using ofContinuous_norm_le f

/-- The actual L² inclusion commutes with a genuine continuous-field Bochner
integral. -/
theorem ofContinuous_integral {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F : A → C(Torus, Coefficient)} (hF : Integrable F μ) :
    ofContinuous (∫ a, F a ∂μ) = ∫ a, ofContinuous (F a) ∂μ :=
  (continuousToL2.integral_comp_comm hF).symm

/-- Evaluation of a Bochner integral in the uniform-norm continuous-function
space is actual pointwise integration. -/
theorem continuous_integral_apply {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F : A → C(Torus, Coefficient)} (hF : Integrable F μ) (q : Torus) :
    (∫ a, F a ∂μ) q = ∫ a, F a q ∂μ := ContinuousMap.integral_apply hF q

/-- The actual Sobolev inclusion commutes with Bochner integration whenever
the order is nonnegative.  Completeness is the proved theorem. -/
theorem sobolev_integral_underlying {s : ℝ} (hs : 0 ≤ s)
    {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F : A → Sobolev s} (hF : Integrable F μ) :
    (∫ a, F a ∂μ).1 = ∫ a, (F a).1 ∂μ := by
  let : CompleteSpace (Sobolev s) := completeSpace_of_nonneg hs
  exact ((inclusion s hs).integral_comp_comm hF).symm

/-- Sobolev integral identity from actual representatives.  The premises
are the two genuine integrabilities and a pointwise continuous-field formula;
the desired equality in the weighted Sobolev topology is the conclusion. -/
theorem sobolev_integral_eq_of_values {s : ℝ} (hs : 0 ≤ s)
    {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F : A → Sobolev s} {G : A → C(Torus, Coefficient)}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hFG : ∀ a, (F a).1 = ofContinuous (G a))
    (v : Sobolev s) (g : C(Torus, Coefficient))
    (hv : v.1 = ofContinuous g)
    (hvalues : ∀ q, g q = ∫ a, G a q ∂μ) :
    (∫ a, F a ∂μ) = v := by
  apply Subtype.ext
  rw [sobolev_integral_underlying hs hF, hv]
  have heq : g = ∫ a, G a ∂μ := by
    apply ContinuousMap.ext
    intro q
    rw [continuous_integral_apply hG]
    exact hvalues q
  rw [heq, ofContinuous_integral hG]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall hFG

open SobolevTranslation

abbrev Plane := ℝ × ℝ

/-- The actual real-linear inclusion of planar real vectors into the complex
Fourier coefficient space; the underlying formula is definitionally the two
coordinate inclusions. -/
def planarComplexify : Plane →L[ℝ] Coefficient where
  toFun v := WithLp.toLp 2 ![(v.1 : ℂ), (v.2 : ℂ)]
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  map_smul' c v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  cont := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_ofReal.comp continuous_fst
    · exact Complex.continuous_ofReal.comp continuous_snd

@[simp] theorem planarComplexify_zero_apply (v : Plane) :
    planarComplexify v 0 = (v.1 : ℂ) := rfl

@[simp] theorem planarComplexify_one_apply (v : Plane) :
    planarComplexify v 1 = (v.2 : ℂ) := rfl

/-- Complexification commutes with genuine vector-valued integration. -/
theorem planarComplexify_integral {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F : A → Plane} (hF : Integrable F μ) :
    planarComplexify (∫ a, F a ∂μ) = ∫ a, planarComplexify (F a) ∂μ :=
  (planarComplexify.integral_comp_comm hF).symm

/-- The actual translated field weighted by a real compactly supported scalar. -/
def weightedTranslate (m : ℕ) (u : SmoothVector) (φ : Plane → ℝ) (z : Plane) :
    Sobolev (m : ℝ) := φ z • translateSobolev m u z

def weightedContinuous (u : SmoothVector) (φ : Plane → ℝ) (z : Plane) :
    C(Torus, Coefficient) := φ z • vectorContinuous (translateVector u z)

theorem weightedTranslate_integrable (m : ℕ) (u : SmoothVector) {φ : Plane → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (weightedTranslate m u φ) :=
  (hφ.smul (continuous_translateSobolev m u)).integrable_of_hasCompactSupport hc.smul_right

theorem weightedContinuous_integrable (u : SmoothVector) {φ : Plane → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (weightedContinuous u φ) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hφ.smul (continuous_translateContinuous u)
  · exact hc.smul_right (f' := fun z : Plane => vectorContinuous (translateVector u z))

theorem weightedTranslate_underlying (m : ℕ) (u : SmoothVector) (φ : Plane → ℝ)
    (z : Plane) :
    (weightedTranslate m u φ z).1 = ofContinuous (weightedContinuous u φ z) := by
  exact (LocalTorusForcing.ofContinuous_real_smul (φ z)
    (vectorContinuous (translateVector u z))).symm

/-- This is a genuine Bochner integral in the already proved complete H^m space. -/
def weightedIntegral (m : ℕ) (u : SmoothVector) (φ : Plane → ℝ) : Sobolev (m : ℝ) :=
  ∫ z, weightedTranslate m u φ z

/-- The actual continuous representative of the weighted translate average. -/
def continuousConvolution (u : SmoothVector) (φ : Plane → ℝ) : C(Torus, Coefficient) :=
  ∫ z, weightedContinuous u φ z

theorem continuousConvolution_apply (u : SmoothVector) {φ : Plane → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (q : Torus) :
    continuousConvolution u φ q =
      ∫ z : Plane, φ z • vectorContinuous u (q - LocalTorusForcing.toTorus z) := by
  rw [continuousConvolution, continuous_integral_apply (weightedContinuous_integrable u hφ hc)]
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (fun v : Coefficient => φ z • v) (vectorContinuous_translateVector u z q)

/-- The Sobolev-valued average has precisely the actual continuous
convolution as its underlying L² field. -/
theorem weightedIntegral_underlying (m : ℕ) (u : SmoothVector) {φ : Plane → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (weightedIntegral m u φ).1 = ofContinuous (continuousConvolution u φ) := by
  rw [weightedIntegral, sobolev_integral_underlying (Nat.cast_nonneg m)
    (weightedTranslate_integrable m u hφ hc), continuousConvolution,
    ofContinuous_integral (weightedContinuous_integrable u hφ hc)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (weightedTranslate_underlying m u φ)

/-- A pointwise physical convolution identity identifies the actual Bochner
integral inside H^m.  Both needed integrabilities have already been proved. -/
theorem integral_weightedTranslate_eq_of_values (m : ℕ) (u f : SmoothVector)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hvalues : ∀ q : Torus, vectorContinuous f q =
      ∫ z : Plane, φ z • vectorContinuous (translateVector u z) q) :
    (∫ z : Plane, φ z • translateSobolev m u z) = SmoothSobolev.ofSmoothVector m f := by
  apply sobolev_integral_eq_of_values (Nat.cast_nonneg m)
    (weightedTranslate_integrable m u hφ hc) (weightedContinuous_integrable u hφ hc)
    (weightedTranslate_underlying m u φ) _ (vectorContinuous f) rfl
  exact hvalues

theorem projected_weightedTranslate_integrable (m : ℕ) (u : SmoothVector)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => φ z • projection (m : ℝ) (translateSobolev m u z)) :=
  (hφ.smul ((projection (m : ℝ)).continuous.comp (continuous_translateSobolev m u))).integrable_of_hasCompactSupport hc.smul_right

/-- The actual bounded Leray projection commutes with the actual H^m average. -/
theorem integral_projected_weightedTranslate (m : ℕ) (u : SmoothVector)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ z : Plane, φ z • projection (m : ℝ) (translateSobolev m u z)) =
      projection (m : ℝ) (weightedIntegral m u φ) := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  calc
    _ = ∫ z : Plane, ((projection (m : ℝ)).restrictScalars ℝ)
        (φ z • translateSobolev m u z) := by
      apply integral_congr_ae
      filter_upwards with z
      exact (((projection (m : ℝ)).restrictScalars ℝ).map_smul (φ z) _).symm
    _ = ((projection (m : ℝ)).restrictScalars ℝ)
        (∫ z : Plane, φ z • translateSobolev m u z) :=
      ((projection (m : ℝ)).restrictScalars ℝ).integral_comp_comm
        (weightedTranslate_integrable m u hφ hc)
    _ = _ := rfl

/-- The projected physical convolution formula in the genuine Sobolev space. -/
theorem integral_projected_weightedTranslate_eq_of_values (m : ℕ) (u f : SmoothVector)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hvalues : ∀ q : Torus, vectorContinuous f q =
      ∫ z : Plane, φ z • vectorContinuous (translateVector u z) q) :
    (∫ z : Plane, φ z • projection (m : ℝ) (translateSobolev m u z)) =
      projection (m : ℝ) (SmoothSobolev.ofSmoothVector m f) := by
  rw [integral_projected_weightedTranslate m u hφ hc]
  exact congrArg (projection (m : ℝ))
    (integral_weightedTranslate_eq_of_values m u f hφ hc hvalues)

/-- Closed-subspace membership only needs the translated projected fields
on the actual support of the scalar weight. -/
theorem projected_weightedIntegral_mem (m : ℕ) (u : SmoothVector)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (M : Submodule ℝ (Sobolev (m : ℝ)))
    (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hmem : ∀ z ∈ Function.support φ, projection (m : ℝ) (translateSobolev m u z) ∈ M) :
    projection (m : ℝ) (weightedIntegral m u φ) ∈ M := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  rw [← integral_projected_weightedTranslate m u hφ hc]
  apply AvailabilityIntegration.integral_mem_closed_submodule M hM
    (projected_weightedTranslate_integrable m u hφ hc)
  filter_upwards with z
  by_cases hz : φ z = 0
  · simp only [hz, zero_smul]
    exact M.zero_mem
  · exact M.smul_mem _ (hmem z hz)

theorem projected_convolution_mem_of_values (m : ℕ) (u f : SmoothVector)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hvalues : ∀ q : Torus, vectorContinuous f q =
      ∫ z : Plane, φ z • vectorContinuous (translateVector u z) q)
    (M : Submodule ℝ (Sobolev (m : ℝ)))
    (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hmem : ∀ z ∈ Function.support φ, projection (m : ℝ) (translateSobolev m u z) ∈ M) :
    projection (m : ℝ) (SmoothSobolev.ofSmoothVector m f) ∈ M := by
  rw [← integral_weightedTranslate_eq_of_values m u f hφ hc hvalues]
  exact projected_weightedIntegral_mem m u hφ hc M hM hmem

end FlowAnalysis.SobolevBochner
