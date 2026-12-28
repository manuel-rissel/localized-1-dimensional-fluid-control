module
public import SingleControl.AppendixEstimatesConstant

/-! From a distributional derivative to an absolutely continuous primitive. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : ℝ → E} {φ ψ : ℝ → ℝ}

omit [CompleteSpace E] in
theorem primitive_ac (hg : Integrable g volume) (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in c..t, g r) a b := by
  have hh := (hg.norm.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc
  unfold AbsolutelyContinuousOnInterval at hh ⊢
  refine squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (fun _ => ?_) hh
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [dist_eq_norm,Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable,
    intervalIntegral.integral_interval_sub_left hg.norm.intervalIntegrable hg.norm.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem primitive_weak (hg : Integrable g volume) (a : ℝ) :
    HasWeakTimeDerivativeOn univ (fun t => ∫ r in a..t, g r) g := by
  have hc : Continuous (fun t => ∫ r in a..t, g r) :=
    intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) a
  apply HasWeakTimeDerivativeOn.of_absolutelyContinuousOnInterval hc.locallyIntegrable
    hg.locallyIntegrable (primitive_ac hg a)
  exact (LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable).mono fun _ h => h a

theorem weak_primitive (hab : a < b) (hg : IntegrableOn g (Icc a b))
    (h : HasWeakTimeDerivativeOn (Ioo a b) f g) :
    ∃ c : E, ∀ᵐ t ∂volume.restrict (Icc a b), f t = c + ∫ r in a..t, g r := by
  let G := (Icc a b).indicator g
  have hi : Integrable G volume := (integrable_indicator_iff measurableSet_Icc).mpr hg
  let F := fun t => ∫ r in a..t, G r
  have hG : G =ᵐ[volume.restrict (Ioo a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact indicator_of_mem (Ioo_subset_Icc_self ht) _
  have hw : HasWeakTimeDerivativeOn (Ioo a b) F g :=
    HasWeakTimeDerivativeOn.congr_ae_restrict measurableSet_Ioo
      ((primitive_weak hi a).mono (subset_univ _)) EventuallyEq.rfl hG
  have hz := h.sub hw
  simp only [sub_self] at hz
  obtain ⟨c,hc⟩ := zero_derivative hab (f := fun t => f t - F t) hz
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hc
  refine ⟨c,?_⟩
  filter_upwards [hc, ae_restrict_mem measurableSet_Icc] with t ht h₁
  rw [sub_eq_iff_eq_add.mp ht]
  apply congrArg (c + ·)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h₁.1]
  exact fun r hr => indicator_of_mem (Icc_subset_Icc_right h₁.2 hr) _

end SingleControl.AppendixEstimates
