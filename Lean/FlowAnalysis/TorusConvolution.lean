module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusIntegration
public import FlowAnalysis.PeriodizationUnfolding

@[expose] public section

/-!
# Actual quotient-torus convolution of localized tests

The coordinate quotient preserves subtraction. The proved normalized Haar
cell formula therefore identifies the actual torus convolution of two
descended local tests with the actual lattice periodization of their planar
convolution. The comparison contains neither a supplied unfolding identity
nor a restriction on packet size.
-/

noncomputable section

namespace FlowAnalysis.TorusConvolution

open Set MeasureTheory KillingRigidity TorusFourier LocalTorusForcing
open TorusIntegration PeriodizationUnfolding
open scoped Topology ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- The actual coordinate quotient is compatible with subtraction. -/
theorem toTorus_sub (p q : Plane) : toTorus (p - q) = toTorus p - toTorus q := by
  ext i
  fin_cases i
  · exact AddCircle.coe_sub 1 p.1 q.1
  · exact AddCircle.coe_sub 1 p.2 q.2

/-- The actual torus convolution is integrable because both factors are
continuous on the compact probability Haar space. -/
theorem convolution_integrable (F G : C(Torus, ℝ)) (q : Torus) :
    Integrable (fun r : Torus => F (q - r) * G r) :=
  ((F.continuous.comp (continuous_const.sub continuous_id)).mul G.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- An actual Haar convolution, evaluated on the coordinate quotient, equals
its actual Lebesgue cell integral. -/
theorem convolution_eq_cell (F G : C(Torus, ℝ)) (x : Plane) (a b : ℝ) :
    (∫ q : Torus, F (toTorus x - q) * G q) =
      ∫ y in Icc (a, b) (a + 1, b + 1), F (toTorus (x - y)) * G (toTorus y) := by
  rw [integral_eq_cell (fun q => F (toTorus x - q) * G q)
    ((F.continuous.comp (continuous_const.sub continuous_id)).mul G.continuous) a b]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  dsimp only
  rw [toTorus_sub]

/-- Actual quotient convolution of the two periodized local tests is exactly
the periodization of their actual planar convolution. -/
theorem periodizedTests_convolution {O₁ O₂ : Set Plane}
    (φ : localTests O₁) (K : localTests O₂) (x : Plane) :
    (∫ q : Torus, periodizedTest O₁ φ (toTorus x - q) * periodizedTest O₂ K q) =
      Periodization.periodize 1 (Concentration.testConvolution
        (φ : SchwartzMap Plane ℝ) (K : SchwartzMap Plane ℝ) volume) x := by
  rw [convolution_eq_cell (periodizedTest O₁ φ) (periodizedTest O₂ K) x 0 0]
  exact (periodize_convolution_eq_cell ((φ : SchwartzMap Plane ℝ).smooth ⊤) φ.property.1
    ((K : SchwartzMap Plane ℝ).smooth ⊤).continuous K.property.1 x 0 0).symm

end FlowAnalysis.TorusConvolution
