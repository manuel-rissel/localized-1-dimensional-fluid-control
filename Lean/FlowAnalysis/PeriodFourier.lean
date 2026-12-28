module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodGeometry
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Normalized Haar measure and actual Fourier integrals on a period-L torus

The measure is the product of the two normalized additive-circle Haar
measures. Quotient scaling preserves this measure. The Fourier characters
are identified pointwise with the usual exponentials at physical
frequencies `2π k / L`, and all coefficients are actual quotient integrals.

The coordinate Sobolev norm below uses the weight `(1 + |k|²)^(m/2)`.
Its identification with the weighted integral coefficients is proved; it
is not called the norm with the physical derivative weight.
-/

noncomputable section

namespace FlowAnalysis.PeriodFourier

open Set MeasureTheory PeriodGeometry RealSmoothSobolev FourierLeray
open TorusSobolev TorusFourier TorusSmooth CoreTransportSobolev SobolevLens
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def haar {L : ℝ} (hL : 0 < L) : Measure (PeriodGeometry.Torus L) :=
  Measure.pi (fun _ : Fin 2 => @AddCircle.haarAddCircle L ⟨hL⟩)

instance haar_isProbability {L : ℝ} (hL : 0 < L) : IsProbabilityMeasure (haar hL) := by
  let : Fact (0 < L) := ⟨hL⟩
  unfold haar
  infer_instance

/-- The quotient homeomorphism preserves the actual normalized product Haar measure. -/
theorem torusScale_measurePreserving {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (torusScale hL) (volume : Measure TorusFourier.Torus) (haar hL) := by
  let : Fact (0 < L) := ⟨hL⟩
  apply measurePreserving_pi (fun _ : Fin 2 => AddCircle.haarAddCircle)
    (fun _ : Fin 2 => AddCircle.haarAddCircle)
  intro i
  exact AddMonoidHom.measurePreserving
    (f := (AddCircle.equivAddCircle (1 : ℝ) L one_ne_zero hL.ne').toAddMonoidHom)
    (AddCircle.homeomorphAddCircle (1 : ℝ) L one_ne_zero hL.ne').continuous
    (AddCircle.equivAddCircle (1 : ℝ) L one_ne_zero hL.ne').surjective (by simp)

theorem integral_scale {L : ℝ} (hL : 0 < L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodGeometry.Torus L → E) :
    (∫ q : TorusFourier.Torus, f (torusScale hL q)) = ∫ q, f q ∂haar hL :=
  (torusScale_measurePreserving hL).integral_comp
    (torusScale hL).isClosedEmbedding.measurableEmbedding f

def character {L : ℝ} (hL : 0 < L) (k : Frequency) : C(PeriodGeometry.Torus L, ℂ) :=
  (UnitAddTorus.mFourier k).comp
    ⟨(torusScale hL).symm, (torusScale hL).symm.continuous⟩

@[simp] theorem character_scale {L : ℝ} (hL : 0 < L)
    (k : Frequency) (q : TorusFourier.Torus) :
    character hL k (torusScale hL q) = UnitAddTorus.mFourier k q := by
  change UnitAddTorus.mFourier k ((torusScale hL).symm (torusScale hL q)) = _
  rw [(torusScale hL).symm_apply_apply]

/-- These are the conventional period-L exponential characters, not formal symbols. -/
theorem character_toTorus {L : ℝ} (hL : 0 < L) (k : Frequency) (p : ℝ × ℝ) :
    character hL k (PeriodGeometry.toTorus L p) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ) * p.1 / L) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k 1 : ℂ) * p.2 / L) := by
  change UnitAddTorus.mFourier k ((torusScale hL).symm (PeriodGeometry.toTorus L p)) = _
  rw [torusScale_symm_toTorus, TorusDerivatives.mFourier_pullback,
    _root_.fourier_coe_apply, _root_.fourier_coe_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_one, div_one]
  congr 2 <;> ring

/-- Actual complex components of the physical quotient field. -/
def vectorQuotient {L : ℝ} (hL : 0 < L) (u : Field L) :
    C(PeriodGeometry.Torus L, Coefficient) :=
  (vectorContinuous (ofPeriodicPlanar (PeriodGeometry.pullback hL u)
    (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _))).comp
      ⟨(torusScale hL).symm, (torusScale hL).symm.continuous⟩

theorem vectorQuotient_toTorus {L : ℝ} (hL : 0 < L) (u : Field L) (p : ℝ × ℝ) :
    vectorQuotient hL u (PeriodGeometry.toTorus L p) =
      WithLp.toLp 2 ![(((u : (ℝ × ℝ) → ℝ × ℝ) p).1 : ℂ),
        (((u : (ℝ × ℝ) → ℝ × ℝ) p).2 : ℂ)] := by
  change vectorContinuous (ofPeriodicPlanar (PeriodGeometry.pullback hL u) _ _)
    ((torusScale hL).symm (PeriodGeometry.toTorus L p)) = _
  rw [torusScale_symm_toTorus]
  have he : L • (L⁻¹ • p) = p := by
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  ext i
  fin_cases i
  · change (((u : (ℝ × ℝ) → ℝ × ℝ) (L • (L⁻¹ • p))).1 : ℂ) = _
    rw [he]
    rfl
  · change (((u : (ℝ × ℝ) → ℝ × ℝ) (L • (L⁻¹ • p))).2 : ℂ) = _
    rw [he]
    rfl

@[simp] theorem vectorQuotient_scale {L : ℝ} (hL : 0 < L)
    (u : Field L) (q : TorusFourier.Torus) :
    vectorQuotient hL u (torusScale hL q) =
      vectorContinuous (ofPeriodicPlanar (PeriodGeometry.pullback hL u)
        (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)) q := by
  change vectorContinuous (ofPeriodicPlanar (PeriodGeometry.pullback hL u)
    (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _))
      ((torusScale hL).symm (torusScale hL q)) = _
  rw [(torusScale hL).symm_apply_apply]

/-- Fourier coefficients formed by genuine normalized Haar integration. -/
def coefficient {L : ℝ} (hL : 0 < L) (u : Field L) (k : Frequency) : Coefficient :=
  WithLp.toLp 2 (fun i => ∫ q, character hL (-k) q * vectorQuotient hL u q i ∂haar hL)

theorem coefficient_pullback {L : ℝ} (hL : 0 < L) (u : Field L)
    (m : ℕ) (k : Frequency) :
    coefficient hL u k = fourier (RealSmoothSobolev.realize m (PeriodGeometry.pullback hL u)).val k := by
  ext i
  change (∫ q, character hL (-k) q * vectorQuotient hL u q i ∂haar hL) = _
  rw [← integral_scale hL]
  simp only [character_scale, vectorQuotient_scale]
  exact (ofContinuous_fourier _ k i).symm

/-- A coordinate Sobolev realization into the already genuine unit-torus space. -/
def realize {L : ℝ} (hL : 0 < L) (m : ℕ) : Field L →ₗ[ℝ] Sobolev (m : ℝ) :=
  (RealSmoothSobolev.realize m).comp (PeriodGeometry.pullback hL)

theorem realize_injective {L : ℝ} (hL : 0 < L) (m : ℕ) :
    Function.Injective (realize hL m) := by
  intro u v h
  have he : PeriodGeometry.pullback hL u = PeriodGeometry.pullback hL v :=
    RealSmoothSobolev.realize_injective m h
  apply Subtype.ext
  funext p
  have hp := congrArg (fun w : SmoothField =>
    (w : (ℝ × ℝ) → ℝ × ℝ) (L⁻¹ • p)) he
  simpa only [PeriodGeometry.pullback_apply, smul_smul, mul_inv_cancel₀ hL.ne',
    one_smul] using hp

@[simp] theorem realize_rescale {L : ℝ} (hL : 0 < L) (m : ℕ) (v : SmoothField) :
    realize hL m (rescale hL v) = L • RealSmoothSobolev.realize m v := by
  change RealSmoothSobolev.realize m (PeriodGeometry.pullback hL (rescale hL v)) = _
  rw [pullback_rescale, map_smul]

/-- The norm is identified with weighted actual period-L integral coefficients. -/
theorem norm_sq_fourier {L : ℝ} (hL : 0 < L) (m : ℕ) (u : Field L) :
    ‖realize hL m u‖ ^ 2 =
      ∑' k, ‖(sobolevWeight (m : ℝ) k : ℂ) • coefficient hL u k‖ ^ 2 := by
  rw [TorusSobolev.norm_sq_eq_weighted_sum]
  congr 1
  funext k
  rw [coefficient_pullback hL u m]
  rfl

/-- At order zero the norm is precisely the physical Euclidean L2 integral
with normalized Haar measure, not the maximum norm of a Cartesian pair. -/
theorem norm_zero_sq_integral {L : ℝ} (hL : 0 < L) (u : Field L) :
    ‖realize hL 0 u‖ ^ 2 = ∫ q, ‖vectorQuotient hL u q‖ ^ 2 ∂haar hL := by
  rw [SobolevScale.norm_eq_underlying_of_order_zero (by norm_num)]
  change ‖ofContinuous (vectorContinuous (ofPeriodicPlanar (PeriodGeometry.pullback hL u)
    (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)))‖ ^ 2 = _
  rw [ofContinuous_norm_sq, ← integral_scale hL]
  simp only [vectorQuotient_scale]

/-- Mean here is the normalized actual period-L spatial mean. -/
def physicalMean {L : ℝ} (hL : 0 < L) (u : Field L) : ℝ × ℝ :=
  ∫ q, PeriodGeometry.quotient hL u q ∂haar hL

theorem physicalMean_pullback {L : ℝ} (hL : 0 < L) (u : Field L) :
    physicalMean hL u = PhysicalMean.physicalMean (PeriodGeometry.pullback hL u) := by
  rw [PhysicalMean.physicalMean_eq_haar _ (RealSmoothSobolev.smooth _)
    (RealSmoothSobolev.periodic _)]
  unfold physicalMean
  rw [← integral_scale hL]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  change PhysicalMean.quotient (PeriodGeometry.pullback hL u)
    (RealSmoothSobolev.smooth _) (RealSmoothSobolev.periodic _)
      ((torusScale hL).symm (torusScale hL q)) = _
  rw [(torusScale hL).symm_apply_apply]

theorem physicalMean_rescale {L : ℝ} (hL : 0 < L) (v : SmoothField) :
    physicalMean hL (rescale hL v) = L • PhysicalMean.physicalMean v := by
  rw [physicalMean_pullback, pullback_rescale]
  change (∫ p in Periodization.cell 1, L • (v : (ℝ × ℝ) → ℝ × ℝ) p) = _
  rw [integral_smul]
  rfl

end FlowAnalysis.PeriodFourier
