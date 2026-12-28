module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

@[expose] public section

/-!
# Two-dimensional Ladyzhenskaya interpolation for compact fields

The estimate is derived from Mathlib's proved Gagliardo–Nirenberg–Sobolev
inequality applied to the squared norm. No interpolation estimate is assumed.
The domain carries the ordinary product Lebesgue measure on `ℝ × ℝ`.
-/

noncomputable section

namespace FlowAnalysis.CompactLadyzhenskaya

open MeasureTheory
open scoped ENNReal NNReal

abbrev Plane := ℝ × ℝ

local instance planeVolumeHaar :
    (volume : Measure Plane).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- A fixed interpolation constant depending only on the two-dimensional
domain and its Lebesgue measure. -/
def constant : ℝ≥0 :=
  2 * eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2

/-- Actual `L⁴`–`L²`–gradient interpolation for a compactly supported `C¹`
scalar function on the plane. -/
theorem scalar (u : Plane → ℝ) (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    eLpNorm u 4 volume ^ (2 : ℝ) ≤
      constant * eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
  let q : Plane → ℝ := fun x => ‖u x‖ ^ 2
  have hq : ContDiff ℝ 1 q := hu.norm_sq ℝ
  have hqc : HasCompactSupport q := by
    exact huc.comp_left (g := fun x : ℝ => ‖x‖ ^ 2) (by norm_num)
  have hgns : eLpNorm q 2 volume ≤
      eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2 *
        eLpNorm (fderiv ℝ q) 1 volume := by
    apply eLpNorm_le_eLpNorm_fderiv_one volume hq hqc
    rw [NNReal.holderConjugate_iff]
    norm_num [Module.finrank_prod, Plane]
  have hfd : fderiv ℝ q = fun x =>
      (2 : ℝ) • (innerSL ℝ (u x)).comp (fderiv ℝ u x) := by
    funext x
    simpa [q, two_smul] using
      (hu.differentiable (by norm_num) x).hasFDerivAt.norm_sq.fderiv
  have hproduct : eLpNorm (fderiv ℝ q) 1 volume ≤
      2 * eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
    rw [hfd]
    apply eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (fun x L => (2 : ℝ) • (innerSL ℝ x).comp L) 2 (by fun_prop)
      hu.continuous.aestronglyMeasurable
      (hu.continuous_fderiv (by norm_num)).aestronglyMeasurable
    filter_upwards with x
    calc
      ‖(2 : ℝ) • (innerSL ℝ (u x)).comp (fderiv ℝ u x)‖ =
          2 * ‖(innerSL ℝ (u x)).comp (fderiv ℝ u x)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (‖innerSL ℝ (u x)‖ * ‖fderiv ℝ u x‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = 2 * ‖u x‖ * ‖fderiv ℝ u x‖ := by
        rw [innerSL_apply_norm]
        ring
  calc
    eLpNorm u 4 volume ^ (2 : ℝ) = eLpNorm q 2 volume := by
      rw [show q = fun x => ‖u x‖ ^ (2 : ℝ) by simp [q],
        eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)]
      norm_num
    _ ≤ eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2 *
        eLpNorm (fderiv ℝ q) 1 volume := hgns
    _ ≤ eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2 *
        (2 * eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume) := by
      gcongr
    _ = constant * eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
      simp only [constant]
      push_cast
      ring

/-- Natural powers of actual `Lᵖ` seminorms agree with the ordinary real
integral. This also records the precise normalization of the inequality. -/
theorem integral_norm_pow_eq {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} (v : α → F)
    (hv : AEStronglyMeasurable v μ) (n : ℕ) (hn : n ≠ 0) :
    (∫ x, ‖v x‖ ^ n ∂μ) = (eLpNorm v n μ).toReal ^ n := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun x => pow_nonneg (norm_nonneg _) n)) (hv.norm.pow n)]
  rw [← ENNReal.toReal_pow]
  congr 1
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ)
    (p := (n : ℝ≥0)) (by exact_mod_cast hn) hv
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using h.symm

/-- The scalar interpolation theorem stated using genuine real Lebesgue
integrals; the constant is fixed independently of the function. -/
theorem scalar_integral (u : Plane → ℝ) (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    (∫ x, (u x) ^ 4) ≤ (constant : ℝ) ^ 2 *
      (∫ x, (u x) ^ 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
  have hu2 := hu.continuous.memLp_of_hasCompactSupport huc (p := (2 : ℝ≥0∞)) (μ := volume)
  have hd2 := (hu.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport
    (huc.fderiv (𝕜 := ℝ)) (p := (2 : ℝ≥0∞)) (μ := volume)
  have hfin : (constant : ℝ≥0∞) * eLpNorm u 2 volume *
      eLpNorm (fderiv ℝ u) 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu2.ne) hd2.ne
  have h := ENNReal.toReal_mono hfin (scalar u hu huc)
  rw [ENNReal.rpow_two] at h
  norm_num only [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.rpow_natCast, ENNReal.toReal_pow] at h
  have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (eLpNorm u 4 volume).toReal ^ 2) h 2
  have hiu4 := integral_norm_pow_eq (μ := volume) u hu.continuous.aestronglyMeasurable 4 (by norm_num)
  have hiu2 := integral_norm_pow_eq (μ := volume) u hu.continuous.aestronglyMeasurable 2 (by norm_num)
  have hid2 := integral_norm_pow_eq (μ := volume) (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)).aestronglyMeasurable 2 (by norm_num)
  have habs4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    calc
      _ = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = _ := by ring
  simp only [Real.norm_eq_abs, sq_abs, habs4] at hiu4 hiu2
  norm_num only [Nat.cast_ofNat] at hiu4 hiu2 hid2
  rw [hiu4, hiu2, hid2]
  convert hs using 1 <;> ring

end FlowAnalysis.CompactLadyzhenskaya
