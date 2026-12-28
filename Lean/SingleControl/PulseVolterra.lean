module

public import SingleControl.PulseCell
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Volterra equation with a weak singularity

For a continuous source vanishing at the origin, the integral equation is solved in
an exponentially weighted norm. The lag kernel has an integrable majorant. The
bound can be arbitrarily large since the exponential weight is chosen afterwards.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse
open Set MeasureTheory Filter Topology Real

/-- A measurable kernel with a uniform integrable bound in the lag variable. -/
structure Volterra (K : ℝ → ℝ → ℝ) where
  weight : ℝ → ℝ
  meas : Measurable (Function.uncurry K)
  regular : ∀ u ∈ Ioc (0:ℝ) 1, ContinuousOn (fun t => K t (t-u)) (Icc 0 1)
  dom : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) 1, |K t (t-u)| ≤ weight u
  it : IntegrableOn weight (Ioc 0 1)

namespace Volterra
variable {K : ℝ → ℝ → ℝ} (V : Volterra K)
private abbrev J := Icc (0:ℝ) 1
private abbrev M := volume.restrict (Ioc (0:ℝ) 1)

private def lift (h : C(J,ℝ)) (s : ℝ) : ℝ :=
  h (projIcc 0 1 zero_le_one s) - h ⟨0,le_rfl,zero_le_one⟩

private lemma lift_zero (h : C(J,ℝ)) {s : ℝ} (hs : s ≤ 0) : lift h s = 0 := by
  simp only [lift, projIcc_of_le_left zero_le_one hs, sub_self]

private lemma lift_cont (h : C(J,ℝ)) : Continuous (lift h) :=
  (h.continuous.comp continuous_projIcc).sub continuous_const

private lemma lift_le (h : C(J,ℝ)) (s : ℝ) : |lift h s| ≤ 2 * ‖h‖ := by
  rw [two_mul]
  simp only [lift, ← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _))

private lemma small :
    ∃ a : ℝ, Integrable (fun u => exp (-(a*u)) * V.weight u) M ∧
      (∫ u, exp (-(a*u)) * V.weight u ∂M) ≤ 1/4 := by
  have hm (a : ℝ) :
      AEStronglyMeasurable (fun u => exp (-(a*u)) * V.weight u) M :=
    (show Continuous (fun u : ℝ => exp (-(a*u))) by fun_prop).aestronglyMeasurable.mul
      V.it.aestronglyMeasurable
  have hd (a : ℝ) (ha : 0 ≤ a) :
      ∀ᵐ u ∂M, ‖exp (-(a*u)) * V.weight u‖ ≤ V.weight u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hw := (abs_nonneg _).trans (V.dom 0 ⟨le_rfl,zero_le_one⟩ u hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hw)]
    exact mul_le_of_le_one_left hw (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hu.1.le)))
  have hl : Tendsto (fun a : ℝ => ∫ u, exp (-(a*u)) * V.weight u ∂M) atTop (𝓝 0) := by
    rw [← show (∫ _ : ℝ, (0:ℝ) ∂M) = 0 from integral_zero _ _]
    refine tendsto_integral_filter_of_dominated_convergence V.weight
      (.of_forall hm) ((eventually_ge_atTop (0:ℝ)).mono hd) V.it ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const hu.1)).mul_const (V.weight u)
  obtain ⟨a,ha,ha'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))).exists
  exact ⟨a,V.it.mono' (hm a) (hd a ha),ha'.le⟩

private def F (K : ℝ → ℝ → ℝ) (a : ℝ) (h : C(J,ℝ)) (t : J) (u : ℝ) : ℝ :=
  K t (t-u) * exp (-(a*u)) * lift h (t-u)

include V in
private lemma measF (a : ℝ) (h : C(J,ℝ)) (t : J) : AEStronglyMeasurable (F K a h t) M := by
  have hK : Measurable (fun u : ℝ => K t (t-u)) :=
    V.meas.comp (show Measurable (fun u : ℝ => ((t:ℝ),t-u)) by fun_prop)
  exact ((hK.mul (show Continuous (fun u : ℝ => exp (-(a*u))) by fun_prop).measurable).mul
    ((lift_cont h).comp (show Continuous (fun u : ℝ => t-u) by fun_prop)).measurable).aestronglyMeasurable

private lemma domF (a : ℝ) (h : C(J,ℝ)) (t : J) :
    ∀ᵐ u ∂M, ‖F K a h t u‖ ≤ exp (-(a*u)) * V.weight u * (2*‖h‖) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [F, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_comm |K _ _|]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (V.dom t t.2 u hu) (exp_pos _).le)
    (lift_le _ _) (abs_nonneg _) (mul_nonneg (exp_pos _).le
      ((abs_nonneg _).trans (V.dom t t.2 u hu)))

include V in
/-- A continuous density solving an integral equation of the second kind. -/
theorem solve {f : ℝ → ℝ} (hf : Continuous f) (hzero : f 0 = 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc (0:ℝ) 1,
      g t = f t - ∫ s in (0:ℝ)..t, K t s * g s := by
  obtain ⟨a,ha,ha'⟩ := V.small
  have hi (h : C(J,ℝ)) (t : J) : Integrable (F K a h t) M :=
    (ha.mul_const (2*‖h‖)).mono' (V.measF a h t) (V.domF a h t)
  have hc (h : C(J,ℝ)) : Continuous (fun t : J => ∫ u, F K a h t u ∂M) := by
    refine continuous_of_dominated (F := F K a h) (V.measF a h) (V.domF a h)
      (ha.mul_const (2*‖h‖)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ((V.regular u hu).domRestrict.mul continuous_const).mul
      ((lift_cont h).comp (continuous_subtype_val.sub continuous_const))
  let T : C(J,ℝ) → C(J,ℝ) := fun h =>
    ⟨fun t => exp (-(a*(t:ℝ))) * f t - ∫ u, F K a h t u ∂M,
      (Continuous.mul (by fun_prop) (hf.comp continuous_subtype_val)).sub (hc h)⟩
  have hT : ContractingWith (1/2) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro h k
    refine (ContinuousMap.dist_le (by positivity)).2 ?_
    intro t
    change dist (exp (-(a*(t:ℝ))) * f t - ∫ u, F K a h t u ∂M)
      (exp (-(a*(t:ℝ))) * f t - ∫ u, F K a k t u ∂M) ≤ _
    rw [dist_sub_left, dist_eq_norm, ← integral_sub (hi h t) (hi k t)]
    have he : (fun u => F K a h t u - F K a k t u) = F K a (h-k) t := by
      funext u
      simp only [F, lift, ContinuousMap.sub_apply]
      ring
    rw [he]
    refine (norm_integral_le_of_norm_le (ha.mul_const (2*‖h-k‖)) (V.domF a (h-k) t)).trans ?_
    rw [integral_mul_const,dist_eq_norm]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right ha' (norm_nonneg (h-k))]
  let h := hT.fixedPoint T
  have hh (t : J) : exp (-(a*(t:ℝ))) * f t - (∫ u, F K a h t u ∂M) = h t :=
    DFunLike.congr_fun hT.fixedPoint_isFixedPt t
  have h0 : h ⟨0,le_rfl,zero_le_one⟩ = 0 := by
    rw [← hh, hzero, mul_zero, zero_sub, neg_eq_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero ?_
    intro u hu
    simp only [F, lift_zero h (show (0:ℝ)-u ≤ 0 from sub_nonpos.mpr hu.1.le), mul_zero]
  let g : ℝ → ℝ := fun s => exp (a*s) * lift h s
  refine ⟨g,(by unfold g; exact Continuous.mul (by fun_prop) (lift_cont h)),?_⟩
  intro t ht
  have he : (∫ s in (0:ℝ)..t, K t s * g s) =
      exp (a*t) * ∫ u, F K a h ⟨t,ht⟩ u ∂M := by
    rw [← integral_const_mul]
    have eq : (fun u => exp (a*t) * F K a h ⟨t,ht⟩ u) =
        fun u => K t (t-u) * g (t-u) := by
      funext u
      simp only [F, g]
      rw [mul_sub,sub_eq_add_neg (a*t),exp_add]
      ring
    rw [eq, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right ht.2) ?_, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_comp_sub_left (fun s => K t s * g s) t, sub_self, sub_zero]
    intro u hu
    have hl : t < u := lt_of_not_ge fun hle => hu.2 ⟨hu.1.1,hle⟩
    simp only [g,lift_zero h (sub_nonpos.mpr hl.le),mul_zero]
  rw [he]
  unfold g lift
  rw [projIcc_of_mem zero_le_one ht, h0, sub_zero, ← hh, mul_sub, ← mul_assoc, ← exp_add]
  simp

end Volterra
end SingleControl.Pulse
