module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The terminal trace of a distributional identity

Cut the time test off just before the last time. The derivative of the
cutoff has unit negative mass, supported in a shrinking left neighborhood.
This recovers the endpoint term using only continuity there.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary.Free

open Filter Set MeasureTheory
open scoped Topology

variable {b δ t T : ℝ}

/-- The cutoff is one up to b − 2δ and vanishes from b − δ onwards. -/
def cutoff (b δ t : ℝ) := Real.smoothTransition ((b-t)/δ - 1)

theorem cutoff_smooth (b δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff b δ) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub contDiff_id).div_const _).sub contDiff_const)

theorem cutoff_bound (b δ t : ℝ) : ‖cutoff b δ t‖ ≤ 1 := by
  rw [cutoff,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem cutoff_one (hδ : 0 < δ) (ht : t ≤ b-2*δ) : cutoff b δ t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : 2 ≤ (b-t)/δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith)

theorem cutoff_support (hδ : 0 < δ) {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Ioo 0 T) :
    tsupport (χ * cutoff b δ) ⊆ Ioo 0 b := by
  have hr : tsupport (cutoff b δ) ⊆ Iic (b-δ) := by
    apply closure_minimal _ isClosed_Iic
    intro t ht
    by_contra! hn
    exact ht (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((div_le_iff₀ hδ).mpr (by simp only [mem_Iic] at hn; linarith))))
  intro t ht
  exact ⟨(hs (tsupport_mul_subset_left ht)).1,
    (hr (tsupport_mul_subset_right ht) : t ≤ b-δ).trans_lt (sub_lt_self b hδ)⟩

theorem cutoff_mass (hδ : 0 < δ) (hb : 2*δ < b) :
    (∫ t in Ioo 0 b, -deriv (cutoff b δ) t) = 1 := by
  have hd := cutoff_smooth b δ
  have h := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := b)
    (fun t _ => hd.differentiable (by simp) t)
    ((hd.continuous_deriv (by simp)).intervalIntegrable _ _)
  have hend : cutoff b δ b = 0 := by simp [cutoff,Real.smoothTransition.zero_of_nonpos]
  rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ b), integral_Ioc_eq_integral_Ioo] at h
  rw [integral_neg, h, hend, cutoff_one hδ (by linarith)]
  norm_num

theorem cutoff_integral {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 b)) :
    Tendsto (fun δ => ∫ t in Ioo 0 b, cutoff b δ t * g t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioo 0 b, g t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖) _ _ hg.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (half_pos (sub_pos.mpr ht.2))).filter_mono nhdsWithin_le_nhds]
      with δ hδ h
    rw [cutoff_one hδ (by linarith),one_mul]
  · exact Eventually.of_forall fun δ =>
      (cutoff_smooth b δ).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun δ => Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bound b δ t)

theorem cutoff_trace {q : ℝ → ℝ} (hb : 0 < b) (hq : ContinuousOn q (Icc 0 b)) :
    Tendsto (fun δ => ∫ t in Ioo 0 b, -deriv (cutoff b δ) t * q t) (𝓝[>] 0)
      (𝓝 (q b)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨r,hr,hm⟩ := Metric.continuousWithinAt_iff.mp (hq b ⟨hb.le,le_rfl⟩) _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (half_pos hb)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds] with δ hδ hd₁ hd₂
  change 0 < δ at hδ
  let k := fun t => -deriv (cutoff b δ) t
  have hk : Continuous k := ((cutoff_smooth b δ).continuous_deriv (by simp)).neg
  have hki : IntegrableOn k (Ioo 0 b) := hk.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hqi : IntegrableOn (fun t => k t * q t) (Ioo 0 b) :=
    (hk.continuousOn.mul hq).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmass : (∫ t in Ioo 0 b, k t) = 1 := cutoff_mass hδ (by linarith)
  have hanti : Antitone (cutoff b δ) := fun _ _ h =>
    Real.smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right
      (sub_le_sub_left h b) hδ.le) 1)
  have hpos (t : ℝ) : 0 ≤ k t := neg_nonneg.mpr hanti.deriv_nonpos
  rw [Real.dist_eq]
  change |(∫ t in Ioo 0 b, k t * q t) - q b| < ε
  calc
    _ = |∫ t in Ioo 0 b, k t * q t - k t * q b| := by
      rw [integral_sub hqi (hki.mul_const _),integral_mul_const,hmass,one_mul]
    _ ≤ _ := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo 0 b, k t * (ε/2) := by
      apply integral_mono_ae ((hqi.sub (hki.mul_const _)).abs) (hki.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Pi.sub_apply,← mul_sub,abs_mul,abs_of_nonneg (hpos t)]
      rcases lt_or_ge t (b-2*δ) with h|h
      · have hloc : cutoff b δ =ᶠ[𝓝 t] fun _ => 1 :=
          (eventually_lt_nhds h).mono fun _ hu => cutoff_one hδ hu.le
        have hz : k t = 0 := by simp [k,hloc.deriv_eq]
        simp [hz]
      · apply mul_le_mul_of_nonneg_left _ (hpos t)
        rw [← Real.dist_eq]
        apply (hm (Ioo_subset_Icc_self ht) _).le
        rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
        linarith
    _ < ε := by rw [integral_mul_const,hmass,one_mul]; exact half_lt_self hε

theorem terminal_trace {q g : ℝ → ℝ} (hb : 0 < b)
    (hg : IntegrableOn g (Ioo 0 b)) (hq : ContinuousOn q (Icc 0 b))
    (h : ∀ δ > 0, (∫ t in Ioo 0 b, cutoff b δ t * g t +
      -deriv (cutoff b δ) t * q t) = 0) :
    (∫ t in Ioo 0 b, g t) = -q b := by
  apply eq_neg_of_add_eq_zero_left
  apply tendsto_nhds_unique ((cutoff_integral hg).add (cutoff_trace hb hq))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hc := cutoff_smooth b δ
  exact (h δ hδ).symm.trans (integral_add
    (hg.bdd_mul hc.continuous.aestronglyMeasurable
      (Eventually.of_forall (cutoff_bound b δ)))
    (((hc.continuous_deriv (by simp)).neg.continuousOn.mul hq).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self))


/-- Reflect the cutoff about the final time to test an initial trace. -/
def initialCutoff (b T δ : ℝ) := cutoff (T-b) δ ∘ fun t => T-t

theorem initialCutoff_smooth (b T δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (initialCutoff b T δ) :=
  (cutoff_smooth _ _).comp (contDiff_const.sub contDiff_id)

theorem initialCutoff_support (hδ : 0 < δ) {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Ioo 0 T) :
    tsupport (χ * initialCutoff b T δ) ⊆ Ioo b T := by
  have hr : tsupport (initialCutoff b T δ) ⊆ Ici (b+δ) := by
    apply closure_minimal _ isClosed_Ici
    intro t ht
    by_contra! hn
    exact ht (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((div_le_iff₀ hδ).mpr (by simp only [mem_Ici] at hn; linarith))))
  intro t ht
  exact ⟨(lt_add_of_pos_right b hδ).trans_le (hr (tsupport_mul_subset_right ht)),
    (hs (tsupport_mul_subset_left ht)).2⟩

theorem initial_trace {q g : ℝ → ℝ} (hb : b < T)
    (hg : IntegrableOn g (Icc b T)) (hq : ContinuousOn q (Icc b T))
    (h : ∀ δ > 0, (∫ t in Ioo b T, initialCutoff b T δ t * g t +
      -deriv (initialCutoff b T δ) t * q t) = 0) :
    (∫ t in Ioo b T, g t) = q b := by
  have hp := sub_pos.mpr hb
  have hi : IntegrableOn (fun x => g (T-x)) (Ioo 0 (T-b)) := by
    have hi := ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr hg).comp_sub_left T
    rw [sub_self] at hi
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le).mp hi.symm
  have hc : ContinuousOn (fun x => -q (T-x)) (Icc 0 (T-b)) := by
    apply ContinuousOn.neg
    refine hq.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro x hx
    simp only [mem_Icc] at hx
    exact ⟨by linarith, by linarith⟩
  have he (f : ℝ → ℝ) : (∫ t in Ioo 0 (T-b), f (T-t)) = ∫ t in Ioo b T, f t := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hp.le,
      intervalIntegral.integral_comp_sub_left,sub_sub_cancel,sub_zero,
      intervalIntegral.integral_of_le hb.le,integral_Ioc_eq_integral_Ioo]
  rw [← he]
  have hc' : - -q (T-(T-b)) = q b := by simp
  refine Eq.trans (terminal_trace hp hi hc ?_) hc'
  intro δ hδ
  have hd (t : ℝ) : deriv (initialCutoff b T δ) t = -deriv (cutoff (T-b) δ) (T-t) := by
    rw [initialCutoff,deriv_comp (h := fun x => T-x) t ((cutoff_smooth _ _).differentiable (by simp) _)
      (differentiableAt_id.const_sub _)]
    simp
  have hm := h δ hδ
  rw [← he] at hm
  simp only [hd] at hm
  simpa only [sub_sub_cancel,neg_neg,mul_neg,neg_mul,initialCutoff,Function.comp_apply] using hm

end LocalizedBoundary.Free
