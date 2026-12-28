module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicStressConvolution
public import FlowAnalysis.SobolevBochner
public import FlowAnalysis.TranslatedInteractions

@[expose] public section

/-!
# Lens convolution is an actual Sobolev integral of mixed interactions

The physical planar stress-convolution identity is complexified and descended
to the quotient torus. The actual bounded inclusions into L² identify the
genuine H^m-valued Bochner integral with the smooth lens field. The actual
Leray projection commutes with this integral. Finally, the physical
no-cross-image identity replaces each translated normalized kernel by the
mixed interaction of the two centered periodic vortices.

All integrabilities are proved from compact scalar support and genuine
continuity in the indicated Banach space. The closed-subspace implication
requires the actual interactions only at points where the weight is nonzero.
It is a static assertion; dynamic realization of those interactions by a
finite-dimensional Navier--Stokes control is not a premise hidden in a
definition and is not a conclusion of this module.
-/

noncomputable section

namespace FlowAnalysis.LensBochner

open Set MeasureTheory TorusFourier TorusSobolev TorusSmooth
open PhysicalStress SobolevLens SobolevTranslation SobolevBochner
open TranslatedInteractions

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The actual continuous representative satisfies the pointwise physical
convolution formula. Complexification commutes with a genuinely integrable
real planar field; this is not a formal exchange of symbols. -/
theorem lensSmooth_values (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (q : Torus) :
    vectorContinuous (lensSmooth a hR η hc hφ) q =
      ∫ z : Plane, φ z • vectorContinuous
        (translateVector (kernelDivergenceSmooth a R η) z) q := by
  obtain ⟨p, rfl⟩ := LocalTorusForcing.toTorus_surjective q
  have hl : vectorContinuous (lensSmooth a hR η hc hφ) (LocalTorusForcing.toTorus p) =
      planarComplexify (periodicLensDivergence a 1 R η φ p) := by
    ext i
    fin_cases i <;> rfl
  have hr (z : Plane) : vectorContinuous
      (translateVector (kernelDivergenceSmooth a R η) z) (LocalTorusForcing.toTorus p) =
      planarComplexify (kernelDivergence a 1 R η (p - z)) := by
    ext i
    fin_cases i <;> rfl
  rw [hl]
  simp_rw [hr]
  have hi := PeriodicStressConvolution.integrable_weighted_translate
    hφ.continuous hc (kernelDivergence_contDiff a zero_lt_one R η).continuous p
  rw [PeriodicStressConvolution.periodicLensDivergence_eq_integral
    a zero_lt_one R η hc hφ p]
  change planarComplexify (∫ z : Plane, φ z • kernelDivergence a 1 R η (p - z)) = _
  rw [planarComplexify_integral hi]
  apply integral_congr_ae
  filter_upwards with z
  exact planarComplexify.map_smul (φ z) _

/-- The unprojected smooth lens force equals the actual Bochner integral
of its translated normalized kernel divergence in the normed space H^m. -/
theorem lensSobolev_eq_integral (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    lensSobolev m a hR η hc hφ =
      ∫ z : Plane, φ z • translateSobolev m (kernelDivergenceSmooth a R η) z :=
  (integral_weightedTranslate_eq_of_values m (kernelDivergenceSmooth a R η)
    (lensSmooth a hR η hc hφ) hφ.continuous hc
    (lensSmooth_values a hR η hc hφ)).symm

/-- The already constructed Leray projection commutes with the actual
Sobolev-valued averaging operation. -/
theorem projectedLens_eq_integral_kernel (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    projectedLens m a hR η hc hφ =
      ∫ z : Plane, φ z • projection (m : ℝ)
        (translateSobolev m (kernelDivergenceSmooth a R η) z) :=
  (integral_projected_weightedTranslate_eq_of_values m (kernelDivergenceSmooth a R η)
    (lensSmooth a hR η hc hφ) hφ.continuous hc
    (lensSmooth_values a hR η hc hφ)).symm

/-- Compact weights make the actual normalized mixed-interaction family
integrable in H^m. No norm bound on the inverse mass uniform in η is used. -/
theorem normalizedInteraction_integrable (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) :
    Integrable (fun z : Plane =>
      (φ z / LensKernel.mass R η) • projectedMixedInteraction m a hR η z) := by
  have hi := (projected_weightedTranslate_integrable m
    (mixedTransportSmooth a hR η) hφ hc).fun_smul ((LensKernel.mass R η)⁻¹)
  simpa only [projectedMixedInteraction, div_eq_mul_inv, smul_smul, mul_comm] using hi

/-- The central physical identity: the projected lens-convolution force
is an actual integral of the actual projected two-vortex interactions.
The no-cross-image margin is an explicit hypothesis. -/
theorem projectedLens_eq_integral_interactions (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (hsmall : 2 * PeriodicVortices.packetRadius a R η < 1)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    projectedLens m a hR η hc hφ =
      ∫ z : Plane, (φ z / LensKernel.mass R η) • projectedMixedInteraction m a hR η z := by
  rw [projectedLens_eq_integral_kernel m a hR η hc hφ]
  apply integral_congr_ae
  filter_upwards with z
  rw [projected_translated_kernel_eq m a hR η hsmall z]
  simp only [smul_smul, div_eq_mul_inv]

/-- A uniform packet margin suffices for every admissible lens parameter. -/
theorem projectedLens_eq_integral_interactions_uniform (m : ℕ) (a : Circle) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4)
    (hsmall : 2 * ((1 + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖) * R) < 1)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    projectedLens m a hR η hc hφ =
      ∫ z : Plane, (φ z / LensKernel.mass R η) • projectedMixedInteraction m a hR η z :=
  projectedLens_eq_integral_interactions m a hR η
    ((mul_le_mul_of_nonneg_left (PeriodicVortices.packetRadius_le_uniform a hR hη hηR)
      (by norm_num)).trans_lt hsmall) hc hφ

/-- Closed-subspace membership of the actual translated mixed interactions
on the weight support gives membership of the genuine projected lens force.
Thus membership of the lens-convolution family is a conclusion. -/
theorem projectedLens_mem_of_interactions (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) (hsmall : 2 * PeriodicVortices.packetRadius a R η < 1)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hmem : ∀ z ∈ Function.support φ, projectedMixedInteraction m a hR η z ∈ M) :
    projectedLens m a hR η hc hφ ∈ M := by
  let : CompleteSpace (Sobolev (m : ℝ)) := completeSpace_of_nonneg (Nat.cast_nonneg m)
  rw [projectedLens_eq_integral_interactions m a hR η hsmall hc hφ]
  apply AvailabilityIntegration.integral_mem_closed_submodule M hM
    (normalizedInteraction_integrable m a hR η hc hφ.continuous)
  filter_upwards with z
  by_cases hz : φ z = 0
  · simp only [hz, zero_div, zero_smul]
    exact M.zero_mem
  · exact M.smul_mem _ (hmem z hz)

/-- The same support-sensitive membership conclusion under the single
uniform margin used for a family of concentrating lens parameters. -/
theorem projectedLens_mem_of_interactions_uniform (m : ℕ) (a : Circle) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4)
    (hsmall : 2 * ((1 + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖) * R) < 1)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (M : Submodule ℝ (Sobolev (m : ℝ))) (hM : IsClosed (M : Set (Sobolev (m : ℝ))))
    (hmem : ∀ z ∈ Function.support φ, projectedMixedInteraction m a hR η z ∈ M) :
    projectedLens m a hR η hc hφ ∈ M :=
  projectedLens_mem_of_interactions m a hR η
    ((mul_le_mul_of_nonneg_left (PeriodicVortices.packetRadius_le_uniform a hR hη hηR)
      (by norm_num)).trans_lt hsmall) hc hφ M hM hmem

end FlowAnalysis.LensBochner
