module

public import SingleControl.PulseVolterra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Integrating a Volterra kernel on a triangle

An integrable bound in the lag variable suffices for Fubini on each smaller
triangle. Neither the value nor the continuity on the diagonal is required.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Volterra
open Set MeasureTheory Filter Topology Real

variable {K : ℝ → ℝ → ℝ} (V : Volterra K)

def mulDensity {g : ℝ → ℝ} (hg : Continuous g) :
    Volterra (fun t s => K t s * g s) := by
  let h := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨fun u => V.weight u * h.choose, V.meas.mul (hg.measurable.comp measurable_snd),
    fun u hu => (V.regular u hu).mul
      (hg.comp (continuous_id.sub continuous_const)).continuousOn, ?_, V.it.mul_const _⟩
  intro t ht u hu
  have hm : t - u ∈ Icc (-1:ℝ) 1 := by
    constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]
  rw [abs_mul]
  exact mul_le_mul (V.dom t ht u hu) (by simpa using h.choose_spec _ hm)
    (abs_nonneg _) ((abs_nonneg _).trans (V.dom t ht u hu))

def divide (c : ℝ) : Volterra (fun t s => K t s / c) := by
  refine ⟨fun u => V.weight u / |c|,V.meas.div_const c,
    fun u hu => (V.regular u hu).div_const c, ?_,V.it.div_const _⟩
  intro t ht u hu
  rw [abs_div]
  exact div_le_div_of_nonneg_right (V.dom t ht u hu) (abs_nonneg _)

include V in
theorem solve_mul {f : ℝ → ℝ} (hf : Continuous f) (hzero : f 0 = 0) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc (0:ℝ) 1,
      c * g t + (∫ s in (0:ℝ)..t, K t s * g s) = f t := by
  obtain ⟨g,hg,he⟩ := (V.divide c).solve (hf.div_const c) (by simp [hzero])
  refine ⟨g,hg,fun t ht => ?_⟩
  specialize he t ht
  simp only [div_mul_eq_mul_div, intervalIntegral.integral_div] at he
  field_simp at he
  linarith

private lemma lag {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    IntegrableOn (fun v => V.weight (v-s)) (Ioc s t) ∧
    (∫ v in Ioc s t, V.weight (v-s)) ≤ ∫ u in Ioc (0:ℝ) 1, V.weight u := by
  have hle : t-s ≤ 1 := by linarith
  have h0 := sub_nonneg.mpr hst
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr V.it
  constructor
  · have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr
      (V.it.mono_set (Ioc_subset_Ioc_right hle))
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    simpa using hi'.comp_sub_right s
  · rw [← intervalIntegral.integral_of_le hst,intervalIntegral.integral_comp_sub_right,sub_self,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_mono_interval le_rfl h0 hle ?_ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (abs_nonneg _).trans (V.dom 0 ⟨le_rfl,zero_le_one⟩ u hu)

private lemma line {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    IntegrableOn (fun v => K v s) (Ioc s t) ∧
    (∫ v in Ioc s t, ‖K v s‖) ≤ ∫ u in Ioc (0:ℝ) 1, V.weight u := by
  obtain ⟨hi,hb⟩ := V.lag hs hst ht
  have hd : ∀ᵐ v ∂volume.restrict (Ioc s t), ‖K v s‖ ≤ V.weight (v-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hh := V.dom v ⟨hs.trans hv.1.le, hv.2.trans ht⟩ (v-s)
      ⟨sub_pos.mpr hv.1,by linarith [hv.2]⟩
    simpa using hh
  have hint : IntegrableOn (fun v => K v s) (Ioc s t) :=
    hi.mono' (V.meas.comp (show Measurable (fun v : ℝ => (v,s)) by fun_prop)).aestronglyMeasurable hd
  exact ⟨hint,(integral_mono_ae hint.norm hi hd).trans hb⟩

include V in
theorem slice {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    IntervalIntegrable (fun v => K v s) volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (V.line hs hst ht).1

include V in
theorem swap {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ s in (0:ℝ)..t, ∫ v in s..t, K v s) = ∫ v in (0:ℝ)..t, ∫ s in (0:ℝ)..v, K v s := by
  let B : ℝ → ℝ → ℝ := fun s v => if s < v then K v s else 0
  let μ := volume.restrict (Ioc (0:ℝ) t)
  have hm : AEStronglyMeasurable (Function.uncurry B) (μ.prod μ) :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (V.meas.comp measurable_swap) measurable_const).aestronglyMeasurable
  have hb (s : ℝ) : B s = (Ioi s).indicator (fun v => K v s) := rfl
  have hi : Integrable (Function.uncurry B) (μ.prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change IntegrableOn (B s) (Ioc 0 t)
      rw [hb,integrableOn_indicator_iff measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,max_eq_right hs.1.le]
      exact (V.line hs.1.le hs.2 ht.2).1
    · refine (integrable_const (μ := μ) (∫ u in Ioc (0:ℝ) 1, V.weight u)).mono'
        hm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change ‖∫ v in Ioc (0:ℝ) t, ‖B s v‖‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun v => norm_nonneg _),hb]
      simp only [norm_indicator_eq_indicator_norm,setIntegral_indicator measurableSet_Ioi,
        Ioc_inter_Ioi,max_eq_right hs.1.le]
      exact (V.line hs.1.le hs.2 ht.2).2
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  refine Eq.trans ?_ ((integral_integral_swap (f := B) hi).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    change (∫ v in s..t, K v s) = ∫ v in Ioc (0:ℝ) t, B s v
    rw [hb,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,max_eq_right hs.1.le,
      intervalIntegral.integral_of_le hs.2]
  · refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have he : (Ioc 0 t ∩ Iio v) = Ioo 0 v := by
      ext s
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hv.2⟩,h.2⟩⟩
    change (∫ s in Ioc (0:ℝ) t, (Iio v).indicator (K v) s) = ∫ s in (0:ℝ)..v, K v s
    rw [setIntegral_indicator measurableSet_Iio,he,intervalIntegral.integral_of_le hv.1.le,
      integral_Ioc_eq_integral_Ioo]

end SingleControl.Pulse.Volterra
