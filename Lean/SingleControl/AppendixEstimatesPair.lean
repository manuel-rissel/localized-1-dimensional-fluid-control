module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import SingleControl.AppendixEstimatesLimit

/-! Energy identity for bounded linear regularizations of a dual primitive. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
local notation "μ" => volume.restrict (Icc a b)

theorem ac_integral (h : a ≤ b) {g : ℝ → E} (hg : IntegrableOn g (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in a..t, g r) a b := by
  let G := (Icc a b).indicator g
  have hi : Integrable G volume := (integrable_indicator_iff measurableSet_Icc).mpr hg
  refine (primitive_ac hi a a b).congr ?_
  rw [uIcc_of_le h]
  intro t ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun r hr => indicator_of_mem (Icc_subset_Icc_right ht.2 hr) _

theorem ac_curve (h : a ≤ b) (q : Lp E 2 μ) (c : E) :
    AbsolutelyContinuousOnInterval (curve q c) a b :=
  ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (ac_integral h ((Lp.memLp q).integrable (by norm_num)))

theorem curve_derivative [CompleteSpace E] (h : a ≤ b) (q : Lp E 2 μ) (c : E) :
    ∀ᵐ t ∂μ, HasDerivAt (curve q c) (q t) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
    ((Lp.memLp q).integrable (by norm_num))
  have hd := IntervalIntegrable.ae_hasDerivAt_integral hi
  rw [uIcc_of_le h] at hd
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hd] with t ht he
  exact (he ht a (left_mem_Icc.mpr h)).const_add c

theorem pair_integral [CompleteSpace E] (L : E →L[ℝ] Y)
    (q : Lp E 2 μ) (c : E) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖L (curve q c t)‖^2 - ‖L (curve q c s)‖^2 =
      ∫ r in s..t, 2 * ⟪L (curve q c r), L (q r)⟫_ℝ := by
  have hab := hs.1.trans hs.2
  have hi := uIcc_subset_Icc hs ht
  have hac := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
    (L.lipschitzWith.comp_absolutelyContinuousOnInterval (ac_curve hab q c))
  have hd : AbsolutelyContinuousOnInterval (fun r => ‖L (curve q c r)‖^2) s t := by
    simp only [pow_two]
    exact (hac.mul hac).mono (by rwa [uIcc_of_le hab])
  rw [← hd.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans hi)
    (curve_derivative hab q c)] with r hr
  exact (L.hasFDerivAt.comp_hasDerivAt r hr).norm_sq.deriv

end SingleControl.AppendixEstimates
