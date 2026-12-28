module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import FlowAnalysis.IntegrableCoefficientGronwall
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-dependent tests for energy solutions

Forcing in space-time L² need not be continuous at a given time. Subtracting
its integrated pairing first gives a differentiable scalar at every interior
time. A one-sided fundamental theorem then allows a comparison estimate that
only assumes spatial H¹ regularity almost everywhere.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set Filter MeasureTheory Registry Asymptotics
open scoped Topology

set_option maxHeartbeats 700000

variable {T ν t : ℝ} {u v f : ℝ → L2} {x : L2}

theorem prefix_integrable {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg.mono_set (Icc_subset_Icc_right ht.2))

theorem prefix_continuous {g : ℝ → ℝ} (hT : 0 ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    ContinuousOn (fun r => ∫ s in (0:ℝ)..r, g s) (Icc 0 T) := by
  rw [← uIcc_of_le hT] at hg ⊢
  exact intervalIntegral.continuousOn_primitive_interval hg

theorem prefix_derivative {g : ℝ → ℝ} (ht : t ∈ Ioo 0 T) (hg : ContinuousOn g (Icc 0 T)) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..r, g s) (g t) t := by
  have hi : IntegrableOn g (Icc 0 T) := hg.integrableOn_compact isCompact_Icc
  apply intervalIntegral.integral_hasDerivAt_right
  · exact prefix_integrable hi (mem_Icc_of_Ioo ht)
  · exact ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, hi.aestronglyMeasurable⟩
  · exact hg.continuousAt (Icc_mem_nhds ht.1 ht.2)

private theorem force_remainder (ht : t ∈ Ioo 0 T)
    (hf : IntegrableOn (fun s => ‖f s‖) (Icc 0 T))
    (hv : DifferentiableAt ℝ v t)
    (hi : IntegrableOn (fun s => pairing (f s) (v s) - pairing (f s) (v t)) (Icc 0 T)) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..r, pairing (f s) (v s) - pairing (f s) (v t)) 0 t := by
  obtain ⟨C,hC,hb⟩ := hv.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨a,b,ht',hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds hb.bound
  let F := fun r => ∫ s in (0:ℝ)..r, ‖f s‖
  have hc : ContinuousAt F t :=
    (prefix_continuous (ht.1.trans ht.2).le hf).continuousAt (Icc_mem_nhds ht.1 ht.2)
  rw [hasDerivAt_iff_isLittleO]
  apply IsLittleO.of_bound
  intro ε hε
  have hm : ∀ᶠ r in 𝓝 t, |F r - F t| < ε / C :=
    (Metric.continuousAt_iff.mp hc _ (div_pos hε hC) |>.elim fun δ hδ => by
      filter_upwards [Metric.ball_mem_nhds t hδ.1] with r hr
      exact Real.dist_eq _ _ ▸ hδ.2 hr)
  have ht0 := mem_Icc_of_Ioo ht
  filter_upwards [hm, hn, Icc_mem_nhds ht.1 ht.2] with r hr hr' hr0
  simp only [smul_zero, sub_zero]
  rw [intervalIntegral.integral_interval_sub_left
    (prefix_integrable hi hr0) (prefix_integrable hi ht0)]
  have hfr := prefix_integrable hf hr0
  have hft := prefix_integrable hf ht0
  let A := C * ‖r - t‖
  have hA : 0 ≤ A := mul_nonneg hC.le (norm_nonneg _)
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le ?_
    ((hft.symm.trans hfr).const_mul A)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs'
    have hs0 := uIoc_subset_uIcc hs'
    have hvs : ‖v s - v t‖ ≤ C * ‖s - t‖ := hs (uIcc_subset_Icc ht' hr' hs0)
    have hv' : ‖v s - v t‖ ≤ A :=
      hvs.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs0) hC.le)
    rw [pairing,pairing,← Complex.sub_re,← inner_sub_right,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hv' (norm_nonneg _)).trans_eq (mul_comm _ _)))
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hA,
      ← intervalIntegral.integral_interval_sub_left hfr hft]
    change C * ‖r - t‖ * |F r - F t| ≤ ε * ‖r - t‖
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp hr.le) (norm_nonneg _)

private theorem pairing_variation (hu : ContinuousAt u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s => pairing (u s) (v s) - pairing (u s) (v t))
      (pairing (u t) (deriv v t)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (Complex.continuous_re.continuousAt.tendsto.comp
    ((hu.continuousWithinAt (s := {t}ᶜ)).tendsto.inner (𝕜 := ℂ)
      hv.hasDerivAt.tendsto_slope)).congr'
  filter_upwards with s
  simp [slope, pairing]
  rw [← algebraMap_smul ℂ (s-t)⁻¹ (v s - v t)]
  simp only [RCLike.algebraMap_eq_ofReal, inner_smul_real_right, Complex.smul_re,
    smul_eq_mul, inner_sub_right, Complex.sub_re]

/-- Differentiate the pairing against a moving velocity after subtracting
the corresponding integrated force. Only the time slice of the test at
the differentiation point needs to be smooth and solenoidal. -/
theorem moving_test (hu : Solution ν T x f u) (ht : t ∈ Ioo 0 T)
    (hf : IntegrableOn (fun s => ‖f s‖) (Icc 0 T))
    (hv : DifferentiableAt ℝ v t)
    (hi : IntegrableOn (fun s => pairing (f s) (v s)) (Icc 0 T))
    (hf' : IntegrableOn (fun s => pairing (f s) (v t)) (Icc 0 T))
    {φ : C(Torus,Plane)} (hφ : IsSmooth φ) (hd : ∀ z, divergence (lift φ) z = 0)
    (he : toL2 φ = v t)
    (hc : ContinuousOn (fun s => testedRHS ν (u s) (f s) φ - pairing (f s) (v t)) (Icc 0 T)) :
    HasDerivAt (fun r => pairing (u r) (v r) - ∫ s in (0:ℝ)..r, pairing (f s) (v s))
      (testedRHS ν (u t) (f t) φ + pairing (u t) (deriv v t) - pairing (f t) (v t)) t := by
  have hm := hu.momentum φ hφ hd
  have h₁ := (prefix_derivative ht hc).const_add (pairing (u 0) (v t))
  have h₂ := pairing_variation (hu.continuous.continuousAt (Icc_mem_nhds ht.1 ht.2)) hv
  have h₃ := force_remainder ht hf hv (hi.sub hf')
  have h := (h₁.add h₂).sub h₃
  rw [sub_zero, sub_add_eq_add_sub] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [intervalIntegral.integral_sub (prefix_integrable hm.1 hr) (prefix_integrable hf' hr),
      intervalIntegral.integral_sub (prefix_integrable hi hr) (prefix_integrable hf' hr)]
  have hmr := hm.2 r hr
  rw [he] at hmr
  rw [hmr]
  ring

/-- An everywhere differentiable scalar with an almost everywhere majorant
on its derivative. The integrable majorant can be changed on the exceptional
null set, so the one-sided fundamental theorem applies. -/
theorem sub_le_integral_ae {g g' P : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt g (g' s) s)
    (hi : IntegrableOn P (Icc 0 T))
    (hle : ∀ᵐ s ∂volume.restrict (Icc 0 T), g' s ≤ P s)
    (ht : t ∈ Icc 0 T) : g t - g 0 ≤ ∫ s in (0:ℝ)..t, P s := by
  let Q := fun s => max (g' s) (P s)
  have he : P =ᵐ[volume.restrict (Icc 0 t)] Q := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume
      (Icc_subset_Icc_right ht.2)) hle] with s hs
    exact (max_eq_right hs).symm
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc, integral_congr_ae he,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1
    (hg.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => (hd s (Ioo_subset_Ioo le_rfl ht.2 hs)).hasDerivWithinAt)
    ((hi.mono_set (Icc_subset_Icc_right ht.2)).congr he) (fun s _ => le_max_left _ _)

/-- Integral Gronwall for a continuous energy with an integrable input.
The auxiliary scalar on which to apply the differential Gronwall lemma
contains the full cost of the input over the interval. -/
theorem integral_gronwall {A E F : ℝ → ℝ}
    (hE : ContinuousOn E (Icc 0 T)) (h0 : 0 ≤ E 0)
    (hA : ContinuousOn A (Icc 0 T)) (hn : ∀ s, 0 ≤ A s)
    (hF : IntegrableOn F (Icc 0 T)) (hFn : ∀ s, 0 ≤ F s)
    (hle : ∀ r ∈ Icc 0 T, E r ≤ E 0 + ∫ s in (0:ℝ)..r, A s * E s + F s)
    (ht : t ∈ Icc 0 T) :
    E t ≤ Real.exp (∫ s in (0:ℝ)..T, A s) * (E 0 + ∫ s in (0:ℝ)..T, F s) := by
  have hT := ht.1.trans ht.2
  have hiA : IntegrableOn A (Icc 0 T) := hA.integrableOn_compact isCompact_Icc
  have hi : IntegrableOn (fun s => A s * E s) (Icc 0 T) :=
    (hA.mul hE).integrableOn_compact isCompact_Icc
  have hprefix {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 T)) (hf' : ∀ s, 0 ≤ f s)
      {r : ℝ} (hr : r ∈ Icc 0 T) : (∫ s in (0:ℝ)..r, f s) ≤ ∫ s in (0:ℝ)..T, f s :=
    intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 (Eventually.of_forall hf')
      (prefix_integrable hf ⟨hT,le_rfl⟩)
  let G := fun r => (E 0 + ∫ s in (0:ℝ)..T, F s) + ∫ s in (0:ℝ)..r, A s * E s
  have hG : ContinuousOn G (Icc 0 T) := continuousOn_const.add (prefix_continuous hT hi)
  have hEG (r) (hr : r ∈ Icc 0 T) : E r ≤ G r := by
    have h := hle r hr
    rw [intervalIntegral.integral_add (prefix_integrable hi hr) (prefix_integrable hF hr)] at h
    unfold G
    linarith only [h, hprefix hF hFn hr]
  have h := FlowAnalysis.IntegrableCoefficientGronwall.endpoint_le_exp_integral ∅ ht.1
    (hG.mono (Icc_subset_Icc_right ht.2)) (f' := fun s => A s * E s)
    (fun s hs _ => (prefix_derivative (Ioo_subset_Ioo le_rfl ht.2 hs) (hA.mul hE)).const_add _)
    (hiA.mono_set (Icc_subset_Icc_right ht.2))
    (fun s hs _ => hA.continuousAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    (fun s hs _ => mul_le_mul_of_nonneg_left
      (hEG s ⟨hs.1.le,hs.2.le.trans ht.2⟩) (hn s))
  have hg0 : G 0 = E 0 + ∫ s in (0:ℝ)..T, F s := by simp [G]
  rw [hg0] at h
  exact (hEG t ht).trans (h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hprefix hiA hn ht))
    (add_nonneg h0 (intervalIntegral.integral_nonneg hT (fun s _ => hFn s)))))

end ControlFoundations.EnergyComparison
