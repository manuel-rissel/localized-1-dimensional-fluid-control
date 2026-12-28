module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalTorusForcing
public import FlowAnalysis.LocalizedPeriodizationIntegral

@[expose] public section

/-!
# Normalized torus integrals and actual fundamental cells

The probability Haar integral on the genuine unit torus is identified with
Lebesgue integration of the coordinate pullback over any unit square. The
proof uses the measure-preserving equivalence between two coordinates and a
`Fin 2` function, the normalized unit-circle integral formula, and Fubini.
Both orders of iterated interval integration are supplied for later actual
Fourier differentiation arguments. No integral identification is assumed.
-/

noncomputable section

namespace FlowAnalysis.TorusIntegration

open Set MeasureTheory TorusFourier LocalTorusForcing FourierLeray
open scoped Topology ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At period one, probability Haar measure is exactly the quotient's length
measure, so no normalization factor remains in the interval formula. -/
theorem circle_integral_eq_intervalIntegral (f : UnitAddCircle → E) (a : ℝ) :
    (∫ q : UnitAddCircle, f q) = ∫ x in a..a + 1, f (x : UnitAddCircle) := by
  change (∫ q : UnitAddCircle, f q ∂AddCircle.haarAddCircle) = _
  have h := UnitAddCircle.intervalIntegral_preimage a f
  simpa only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    using h.symm

/-- The `Fin 2` Haar product has the same actual integral as its two coordinates. -/
theorem integral_eq_product (f : Torus → E) :
    (∫ q : Torus, f q) = ∫ p : UnitAddCircle × UnitAddCircle, f ![p.1, p.2] := by
  change (∫ q : Fin 2 → UnitAddCircle, f q) =
    ∫ p : UnitAddCircle × UnitAddCircle, f (Fin.cons p.1 (Fin.cons p.2 finZeroElim))
  have h := (MeasurePreserving.symm _ (volume_preserving_finTwoArrow UnitAddCircle)).integral_comp' f
  simpa only [MeasurableEquiv.finTwoArrow_symm_apply] using h.symm

omit [NormedSpace ℝ E] in
private theorem continuous_product {f : Torus → E} (hf : Continuous f) :
    Continuous (fun p : UnitAddCircle × UnitAddCircle => f ![p.1, p.2]) := by
  apply hf.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Haar integration equals integration over any unit cell, with the first
coordinate integrated on the outside. -/
theorem integral_eq_iterated (f : Torus → E) (hf : Continuous f) (a b : ℝ) :
    (∫ q : Torus, f q) =
      ∫ x in a..a + 1, ∫ y in b..b + 1, f (toTorus (x, y)) := by
  rw [integral_eq_product]
  have hprod : Integrable (fun p : UnitAddCircle × UnitAddCircle => f ![p.1, p.2]) :=
    (continuous_product hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod, integral_prod _ hprod]
  rw [circle_integral_eq_intervalIntegral _ a]
  apply intervalIntegral.integral_congr
  intro x hx
  simpa only [toTorus] using
    circle_integral_eq_intervalIntegral (fun y : UnitAddCircle => f ![(x : UnitAddCircle), y]) b

/-- The same actual cell formula with the second coordinate integrated outside. -/
theorem integral_eq_iterated_symm (f : Torus → E) (hf : Continuous f) (a b : ℝ) :
    (∫ q : Torus, f q) =
      ∫ y in b..b + 1, ∫ x in a..a + 1, f (toTorus (x, y)) := by
  rw [integral_eq_product]
  have hprod : Integrable (fun p : UnitAddCircle × UnitAddCircle => f ![p.1, p.2]) :=
    (continuous_product hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hprod]
  rw [circle_integral_eq_intervalIntegral _ b]
  apply intervalIntegral.integral_congr
  intro y hy
  simpa only [toTorus] using
    circle_integral_eq_intervalIntegral (fun x : UnitAddCircle => f ![x, (y : UnitAddCircle)]) a

omit [NormedSpace ℝ E] in
/-- The actual pullback is integrable on every closed unit square. -/
theorem pullback_integrableOn_cell (f : Torus → E) (hf : Continuous f) (a b : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => f (toTorus p)) (Icc (a, b) (a + 1, b + 1)) :=
  (hf.comp toTorus_continuous).continuousOn.integrableOn_compact isCompact_Icc

/-- Probability Haar integration is exactly Lebesgue integration on any
closed unit square of the coordinate pullback. Boundary sets have zero measure. -/
theorem integral_eq_cell (f : Torus → E) (hf : Continuous f) (a b : ℝ) :
    (∫ q : Torus, f q) =
      ∫ p in Icc (a, b) (a + 1, b + 1), f (toTorus p) := by
  have hcell : Icc (a, b) (a + 1, b + 1) = Icc a (a + 1) ×ˢ Icc b (b + 1) := by
    ext ⟨x, y⟩
    simp only [mem_Icc, Prod.mk_le_mk, mem_prod_eq]
    tauto
  have hint := pullback_integrableOn_cell f hf a b
  rw [hcell] at hint ⊢
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  rw [integral_eq_iterated f hf a b]
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + 1),
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith : b ≤ b + 1),
    ← integral_Icc_eq_integral_Ioc]

/-- The centered cell used for compact packets is a genuine unit fundamental
cell for normalized Haar integration. -/
theorem integral_eq_centeredCell (f : Torus → E) (hf : Continuous f) :
    (∫ q : Torus, f q) =
      ∫ p in LocalizedPeriodizationIntegral.centeredCell 1, f (toTorus p) := by
  rw [LocalizedPeriodizationIntegral.centeredCell_eq_square]
  convert integral_eq_cell f hf (-(1 / 2)) (-(1 / 2)) using 1
  norm_num

/-- The actual vector-valued L² norm is the physical squared-norm integral
on any unit cell, without a supplied Parseval or measure-identification premise. -/
theorem ofContinuous_norm_sq_eq_cell (f : C(Torus, Coefficient)) (a b : ℝ) :
    ‖ofContinuous f‖ ^ 2 =
      ∫ p in Icc (a, b) (a + 1, b + 1), ‖f (toTorus p)‖ ^ 2 := by
  rw [TorusFourier.ofContinuous_norm_sq]
  exact integral_eq_cell (fun q => ‖f q‖ ^ 2) (f.continuous.norm.pow 2) a b

end FlowAnalysis.TorusIntegration
