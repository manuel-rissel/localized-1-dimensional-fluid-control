module
public import Boundary.ForcedEvolution

/-!
# Passage to the limit in the power integral

Curl reconstruction bounds every spectral projection in the velocity space.
The resulting majorant is the product of two square-integrable functions.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem power_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} {w : ℝ → E} {μ : Measure ℝ}
    (hd : MemLp D 2 μ) (hw : MemLp w 2 μ) : Integrable (fun t => D t (w t)) μ := by
  have hc : Continuous fun p : (E →L[ℝ] ℝ) × E => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  exact (hd.norm.integrable_mul hw.norm).mono'
    (hc.comp_aestronglyMeasurable (hd.aestronglyMeasurable.prodMk hw.aestronglyMeasurable))
    (Eventually.of_forall fun t => (D t).le_opNorm _)

private theorem majorant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} {w : ℝ → E} {μ : Measure ℝ}
    (hd : MemLp D 2 μ) (hw : MemLp w 2 μ) (C : ℝ) :
    Integrable (fun t => ‖D t‖ * ‖w t‖ * C) μ :=
  (hd.norm.integrable_mul hw.norm).mul_const C

set_option maxHeartbeats 1250000 in
theorem Domain.power_limit (h : Domain Ω Γ) (m : DirichletModes Ω)
    (w : ℝ → X Ω) (D : ℝ → X Ω →L[ℝ] ℝ) (hd : MemLp D 2 τ) (hw : MemLp w 2 τ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun s : Finset m.ι => ∫ r in (0:ℝ)..t,
      D r (m.strongProjection h.curl_bijective s (w r))) atTop
        (𝓝 (∫ r in (0:ℝ)..t, D r (w r))) := by
  have : Countable m.ι := m.countable
  simp only [intervalIntegral.integral_of_le ht.1]
  have hμ : volume.restrict (Ioc (0:ℝ) t) ≤ τ :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hd' := hd.mono_measure hμ
  have hw' := hw.mono_measure hμ
  let C := ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖ * ‖curl Ω‖
  apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖D r‖ * ‖w r‖ * C)
  · exact Eventually.of_forall fun s => (power_integrable hd'
      ((m.strongProjection h.curl_bijective s).comp_memLp' hw')).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun r => ?_
    refine ((D r).le_opNorm _).trans ?_
    rw [mul_assoc,mul_comm ‖w r‖ C]
    exact mul_le_mul_of_nonneg_left (((m.strongProjection h.curl_bijective s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (m.projection_bound h.curl_bijective s) (norm_nonneg _)))
      (norm_nonneg (D r))
  · exact majorant (E := X Ω) hd' hw' C
  · exact Eventually.of_forall fun r => ((D r).continuous.tendsto _).comp
      (m.projection_converges h.curl_bijective (w r))

end LocalizedBoundary
