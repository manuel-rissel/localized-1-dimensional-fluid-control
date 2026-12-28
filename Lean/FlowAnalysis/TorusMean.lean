module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusIntegration
public import FlowAnalysis.PeriodizationUnfolding

@[expose] public section

/-!
# Actual torus means of localized periodized forces

The normalized Haar mean of every compactly supported local test equals its
actual planar Lebesgue integral. This combines the genuine quotient integral
formula with the proved integer-lattice unfolding identity. In particular,
no support-radius restriction is needed for mean transport.

The actual full-mean Leray projection preserves that mean, so every zero-
integral local vector test produces an actual mean-zero projected torus L²
force. This concerns Bochner means of genuine functions, not only a formal
zero-frequency constraint.
-/

noncomputable section

namespace FlowAnalysis.TorusMean

open Set MeasureTheory KillingRigidity DistributionAffine2D DistributionVortex
open TorusFourier FourierLeray LocalTorusForcing TorusIntegration
open scoped Topology ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- The normalized Haar integral of every genuine local test is its full
planar integral. Compact support may cross any number of period cells. -/
theorem periodizedTest_integral {O : Set Plane} (φ : localTests O) :
    (∫ q : Torus, periodizedTest O φ q) = integralFunctional O φ := by
  rw [integral_eq_cell (periodizedTest O φ) (periodizedTest O φ).continuous 0 0]
  exact PeriodizationUnfolding.integral_periodize_closedCell
    ((φ : SchwartzMap Plane ℝ).smooth ⊤).continuous φ.property.1 0 0

/-- The actual mean of the unprojected torus L² field is the complex-coordinate
embedding of the two planar component integrals. -/
theorem unprojectedForcing_mean {O : Set Plane} (v : VectorTests O) :
    mean (unprojectedForcing O v) = WithLp.toLp 2
      ![(integralFunctional O v.1 : ℂ), (integralFunctional O v.2 : ℂ)] := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change mean (ofContinuous (continuousVector O v)) 0 = (integralFunctional O v.1 : ℂ)
    rw [ofContinuous_mean]
    simp_rw [continuousVector_zero_apply]
    rw [integral_complex_ofReal, periodizedTest_integral]
  · change mean (ofContinuous (continuousVector O v)) 1 = (integralFunctional O v.2 : ℂ)
    rw [ofContinuous_mean]
    simp_rw [continuousVector_one_apply]
    rw [integral_complex_ofReal, periodizedTest_integral]

/-- The actual full-mean Leray projection preserves the transported physical
mean. This concludes an equality of Bochner means of genuine L² functions. -/
theorem forcing_mean {O : Set Plane} (v : VectorTests O) :
    mean (forcing O v) = WithLp.toLp 2
      ![(integralFunctional O v.1 : ℂ), (integralFunctional O v.2 : ℂ)] := by
  rw [forcing_apply, leray_preserves_mean]
  exact unprojectedForcing_mean v

/-- Actual zero-mean torus forcing follows from the actual planar component
mean-zero conditions, with no extra support-size hypothesis. -/
theorem forcing_mean_zero {O : Set Plane} (v : VectorTests O)
    (hv₀ : integralFunctional O v.1 = 0) (hv₁ : integralFunctional O v.2 = 0) :
    mean (forcing O v) = 0 := by
  rw [forcing_mean v, hv₀, hv₁]
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The same physical statement with the actual vector planar integral as input. -/
theorem forcing_mean_zero_of_integral_zero {O : Set Plane} (v : VectorTests O)
    (hv : (∫ p, vectorField v p) = 0) : mean (forcing O v) = 0 := by
  obtain ⟨hv₀, hv₁⟩ := (zero_integral_iff_component_integrals_zero v).mp hv
  exact forcing_mean_zero v hv₀ hv₁

/-- Direct form for an actual smooth compact vector field, with no supplied
quotient mean identity or additional support-radius restriction. -/
theorem smooth_local_forcing_mean_zero {O : Set Plane} {f : Plane → Plane}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hfs : tsupport f ⊆ O)
    (hzero : (∫ p, f p) = 0) :
    mean (forcing O (vectorTestOfSmoothCompact hf hc hfs)) = 0 := by
  exact forcing_mean_zero_of_integral_zero (vectorTestOfSmoothCompact hf hc hfs) hzero

end FlowAnalysis.TorusMean
