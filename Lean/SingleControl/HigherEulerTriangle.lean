module
public import SingleControl.HigherEulerSolve

/-! Integration over the time triangle with one L¹ source.
The factorized integrable bound is sufficient for Fubini's theorem. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Function
open scoped Topology Interval InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {s t : ℝ} {u v f g : ℝ → E}

omit [CompleteSpace E] in
theorem triangle (hst : s ≤ t) (hf : IntegrableOn f (Icc s t)) (hg : IntegrableOn g (Icc s t)) :
    (∫ r in s..t, ∫ a in s..r, ⟪f r,g a⟫_ℝ) =
      ∫ a in s..t, ∫ r in a..t, ⟪f r,g a⟫_ℝ := by
  let A := Icc s t
  let B := {p : ℝ × ℝ | p.2 ≤ p.1}
  let F := B.indicator (fun p => ⟪f p.1,g p.2⟫_ℝ)
  have hB : MeasurableSet B := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hi : Integrable F ((volume.restrict A).prod (volume.restrict A)) := by
    apply Integrable.indicator _ hB
    exact Integrable.op_fst_snd (op := fun a b : E => ⟪a,b⟫_ℝ)
      (continuous_fst.inner continuous_snd)
      ⟨1,fun a b => by rw [one_mul]; exact norm_inner_le_norm _ _⟩ hf hg
  rw [intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap (f := fun r a => F (r,a)) hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have he : (fun a => F (r,a)) = (Iic r).indicator (fun a => ⟪f r,g a⟫_ℝ) := by
      funext a
      by_cases h : a ≤ r <;> simp [F,B,h]
    dsimp only
    rw [intervalIntegral.integral_of_le hr.1,← integral_Icc_eq_integral_Ioc,he,
      integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      show Iic r ∩ A = Icc s r by ext; simp [A]; grind]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro a ha
    have he : (fun r => F (r,a)) = (Ici a).indicator (fun r => ⟪f r,g a⟫_ℝ) := by
      funext r
      by_cases h : a ≤ r <;> simp [F,B,h]
    dsimp only
    rw [intervalIntegral.integral_of_le ha.2,← integral_Icc_eq_integral_Ioc,he,
      integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      show Ici a ∩ A = Icc a t by ext; simp [A]; grind]

theorem inner_left (hf : IntervalIntegrable f volume s t) (v : E) :
    (∫ r in s..t, ⟪f r,v⟫_ℝ) = ⟪∫ r in s..t, f r,v⟫_ℝ := by
  simp_rw [real_inner_comm v]
  exact (innerSL ℝ v).intervalIntegral_comp_comm hf

theorem inner_right (hg : IntervalIntegrable g volume s t) (u : E) :
    (∫ r in s..t, ⟪u,g r⟫_ℝ) = ⟪u,∫ r in s..t, g r⟫_ℝ :=
  (innerSL ℝ u).intervalIntegral_comp_comm hg

omit [CompleteSpace E] in
theorem inner_cont_int (hu : Continuous u) (hg : IntegrableOn g (Icc s t)) :
    IntegrableOn (fun r => ⟪u r,g r⟫_ℝ) (Icc s t) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t) hu.continuousOn
  refine (hg.norm.const_mul B).mono' (hu.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB r hr) (norm_nonneg _))

end SingleControl.HigherEuler
