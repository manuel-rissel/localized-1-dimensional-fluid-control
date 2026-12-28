module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizedLogarithm

@[expose] public section

/-!
# Actual local logarithmic integrability and regularization convergence

The plane in this project has the product maximum norm.  We use a Cartesian
estimate, rather than silently replacing that norm by the Euclidean radius.
On a bounded square, outside the null line with first coordinate zero, the
absolute value of the regularized logarithm is bounded by a fixed constant
plus the absolute value of the one-dimensional logarithm of the first
coordinate.  The latter is locally integrable by the actual one-dimensional
logarithm integral and the product-measure theorem.

This proves local integrability of the actual logarithm of the Euclidean
radius.  It also supplies an integrable majorant for every continuous
compactly supported test.  The final limit is the actual Bochner integral
limit as the regularization parameter tends to zero; no integrability or
limit conclusion is assumed.
-/

noncomputable section

namespace FlowAnalysis.LogarithmIntegralLimit

open Set Filter MeasureTheory GreenLogarithm RegularizedLogarithm
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The exceptional coordinate line has genuine two-dimensional Lebesgue
measure zero, by the product-measure theorem. -/
theorem ae_fst_ne_zero : ∀ᵐ p : Plane, p.1 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae
    ((isClosed_eq continuous_fst continuous_const).measurableSet.compl)).2
  have hx : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hx] with x hx
  exact Filter.Eventually.of_forall fun _ => hx

/-- A one-dimensional logarithm pulled back by the first coordinate is
locally integrable on the actual product plane. -/
theorem locallyIntegrable_log_fst :
    LocallyIntegrable (fun p : Plane => Real.log p.1) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  have hlog : IntegrableOn Real.log (Icc (-R) R) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R ≤ R)).mp
      intervalIntegral.intervalIntegrable_log'
  have hp : IntegrableOn (fun p : Plane => Real.log p.1)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
    have hh := (show Integrable Real.log (volume.restrict (Icc (-R) R)) from hlog).comp_fst
      (volume.restrict (Icc (-R) R))
    simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hh
  apply hp.mono_set
  intro p hpK
  have h1 : |p.1| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans (hKR p hpK)
  have h2 : |p.2| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans (hKR p hpK)
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

theorem locallyIntegrable_abs_log_fst :
    LocallyIntegrable (fun p : Plane => |Real.log p.1|) := by
  rw [locallyIntegrable_iff]
  intro K hK
  simpa only [IntegrableOn, Real.norm_eq_abs] using
    (locallyIntegrable_log_fst.integrableOn_isCompact hK).norm

theorem regularizedLog_measurable (ε : ℝ) : Measurable (regularizedLog ε) := by
  unfold regularizedLog squareRadius
  exact measurable_const.mul (Real.measurable_log.comp
    (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).add measurable_const))

theorem regularizedLog_zero (p : Plane) : regularizedLog 0 p = logRadius p := by
  simp [regularizedLog, logRadius]

theorem logRadius_measurable : Measurable logRadius := by
  have heq : regularizedLog 0 = logRadius := funext regularizedLog_zero
  rw [← heq]
  exact regularizedLog_measurable 0

/-- The fixed Cartesian majorant.  The parameter may have either sign and
may equal zero.  Only the first-coordinate null line is excluded. -/
theorem regularizedLog_abs_le {R ε : ℝ} {p : Plane} (hR : 0 ≤ R)
    (hp : ‖p‖ ≤ R) (hε : |ε| ≤ 1) (hx : p.1 ≠ 0) :
    |regularizedLog ε p| ≤ Real.log (2 * R ^ 2 + 1) + |Real.log p.1| := by
  have h1 : |p.1| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans hp
  have h2 : |p.2| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans hp
  have hs1 : p.1 ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p.1) hR).2 h1
  have hs2 : p.2 ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p.2) hR).2 h2
  have hsε : ε ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg ε) zero_le_one).2 hε
  have hq : 0 < squareRadius p + ε ^ 2 := by
    dsimp [squareRadius]
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg p.2, sq_nonneg ε]
  have hlower : Real.log (p.1 ^ 2) ≤ Real.log (squareRadius p + ε ^ 2) := by
    apply Real.log_le_log (sq_pos_of_ne_zero hx)
    dsimp [squareRadius]
    nlinarith [sq_nonneg p.2, sq_nonneg ε]
  have hupper : Real.log (squareRadius p + ε ^ 2) ≤ Real.log (2 * R ^ 2 + 1) := by
    apply Real.log_le_log hq
    dsimp [squareRadius]
    linarith
  have hC : 0 ≤ Real.log (2 * R ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [sq_nonneg R])
  rw [Real.log_pow] at hlower
  norm_num only [Nat.cast_ofNat] at hlower
  unfold regularizedLog
  apply abs_le.mpr
  constructor <;> nlinarith [abs_nonneg (Real.log p.1), neg_abs_le (Real.log p.1)]

/-- Local integrability is proved for the actual logarithmic function,
including its harmless totalized value at the origin. -/
theorem logRadius_locallyIntegrable : LocallyIntegrable logRadius := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  have hdom : LocallyIntegrable (fun p : Plane =>
      Real.log (2 * R ^ 2 + 1) + |Real.log p.1|) :=
    (locallyIntegrable_const _).add locallyIntegrable_abs_log_fst
  apply Integrable.mono' (hdom.integrableOn_isCompact hK)
    logRadius_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae ae_fst_ne_zero, ae_restrict_mem hK.measurableSet]
    with p hx hp
  simpa only [Real.norm_eq_abs, regularizedLog_zero] using
    regularizedLog_abs_le hR.le (hKR p hp) (by norm_num : |(0 : ℝ)| ≤ 1) hx

/-- Multiplication by a continuous compactly supported test gives an
honest integrable function; the Bochner integral is not using its fallback
value for a nonintegrable expression. -/
theorem integrable_logRadius_mul {f : Plane → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : Integrable (fun p => logRadius p * f p) := by
  simpa only [smul_eq_mul] using
    logRadius_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc

theorem integrable_regularizedLog_mul {ε : ℝ} (hε : 0 < ε)
    {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun p => regularizedLog ε p * f p) :=
  ((regularizedLog_contDiff hε).continuous.mul hf).integrable_of_hasCompactSupport
    hc.mul_left

/-- Pointwise convergence holds at every nonzero point of the plane. -/
theorem tendsto_regularizedLog {p : Plane} (hp : p ≠ 0) :
    Tendsto (fun ε : ℝ => regularizedLog ε p) (𝓝 0) (𝓝 (logRadius p)) := by
  have hi : Tendsto (fun ε : ℝ => squareRadius p + ε ^ 2)
      (𝓝 0) (𝓝 (squareRadius p)) := by
    simpa using tendsto_const_nhds.add ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).pow 2)
  have hl := (Real.continuousAt_log (squareRadius_pos hp).ne').tendsto.comp hi
  simpa only [regularizedLog, logRadius, Function.comp_def] using hl.const_mul (1 / 2 : ℝ)

/-- Dominated convergence for the actual compact-test integrals.  A
two-sided parameter limit is possible because the regularization depends
on the square of the parameter. -/
theorem tendsto_integral_regularizedLog_mul {f : Plane → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun ε : ℝ => ∫ p, regularizedLog ε p * f p) (𝓝 0)
      (𝓝 (∫ p, logRadius p * f p)) := by
  obtain ⟨R, hR, hRf⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  let D : Plane → ℝ := fun p =>
    (Real.log (2 * R ^ 2 + 1) + |Real.log p.1|) * |f p|
  have hdom : LocallyIntegrable (fun p : Plane =>
      Real.log (2 * R ^ 2 + 1) + |Real.log p.1|) :=
    (locallyIntegrable_const _).add locallyIntegrable_abs_log_fst
  have hD : Integrable D := by
    simpa only [D, smul_eq_mul] using
      hdom.integrable_smul_right_of_hasCompactSupport hf.abs hc.abs
  refine tendsto_integral_filter_of_dominated_convergence D ?_ ?_ hD ?_
  · exact Filter.Eventually.of_forall fun ε =>
      ((regularizedLog_measurable ε).mul hf.measurable).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 : ℝ))] with ε hε
    have he : |ε| ≤ 1 := by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hε)
    filter_upwards [ae_fst_ne_zero] with p hx
    by_cases hz : f p = 0
    · simp [D, hz]
    · have hp : p ∈ tsupport f := subset_tsupport f (by simpa only [Function.mem_support] using hz)
      simpa only [D, Real.norm_eq_abs, abs_mul] using
        mul_le_mul_of_nonneg_right (regularizedLog_abs_le hR.le (hRf p hp) he hx)
          (abs_nonneg (f p))
  · filter_upwards [ae_fst_ne_zero] with p hx
    have hp : p ≠ 0 := fun h => hx (by simp only [h, Prod.fst_zero])
    exact (tendsto_regularizedLog hp).mul_const (f p)

/-- The positive-parameter version used to pass from the smooth
regularized integration-by-parts identity to the weak logarithmic identity. -/
theorem tendsto_integral_regularizedLog_mul_pos {f : Plane → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Tendsto (fun ε : ℝ => ∫ p, regularizedLog ε p * f p) (𝓝[>] 0)
      (𝓝 (∫ p, logRadius p * f p)) :=
  (tendsto_integral_regularizedLog_mul hf hc).mono_left nhdsWithin_le_nhds

end FlowAnalysis.LogarithmIntegralLimit
