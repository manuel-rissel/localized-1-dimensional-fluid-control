module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceBochner
public import ControlFoundations.SobolevDissipation

/-!
# Passing the energy balance to strong limits

Use the Bochner representatives of the Fourier energy class. On every
subinterval the viscous dissipation is the difference of two squared
norms, and the work of the force is a real part of an inner product.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyLimit

open Set Filter MeasureTheory FlowAnalysis Registry PeriodRealSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ} {T ν t : ℝ}

theorem norm_sq {f : ℝ → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem tendsto_toLp {fₙ : ℕ → ℝ → E} {f : ℝ → E}
    (hfₙ : ∀ n, MemLp (fₙ n) 2 (volume.restrict (Icc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hlim : Tendsto (fun n => ∫ s in Icc 0 T, ‖fₙ n s - f s‖ ^ 2) atTop (𝓝 0))
    (ht : t ≤ T) :
    Tendsto (fun n => ((hfₙ n).mono_measure (Measure.restrict_mono_set _
      (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right ht))).toLp (fₙ n)) atTop
      (𝓝 ((hf.mono_measure (Measure.restrict_mono_set _
        (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right ht))).toLp f)) := by
  have h : Tendsto (fun n => ∫ s in Icc 0 t, ‖fₙ n s - f s‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
    intro n
    have hs := (hfₙ n).sub hf
    exact setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm
      hs.aestronglyMeasurable).mp hs) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (fun _ hx => Icc_subset_Icc_right ht hx))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards with n
  rw [← MemLp.toLp_sub,← Real.sqrt_sq (norm_nonneg _),norm_sq]
  rfl

variable {uₙ hₙ : ℕ → ℝ → L2} {u h : ℝ → L2}

theorem power_integrable (hh : MemLp h 2 μ) (hu : MemLp u 2 μ) :
    Integrable (fun t => pairing (h t) (u t)) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hh.toLp h) (hu.toLp u)).re.congr
  filter_upwards [hh.coeFn_toLp,hu.coeFn_toLp] with s hs hs'
  simp only [hs,hs',RCLike.re_to_complex,pairing]

theorem power_eq (hh : MemLp h 2 μ) (hu : MemLp u 2 μ) :
    (∫ s, pairing (h s) (u s) ∂μ) = (inner ℂ (hh.toLp h) (hu.toLp u)).re := by
  rw [MeasureTheory.L2.inner_def,← RCLike.re_to_complex,← integral_re
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hh.toLp h) (hu.toLp u))]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp,hu.coeFn_toLp] with s hs hs'
  simp only [hs,hs',RCLike.re_to_complex,pairing]

private abbrev H1 := Space period_pos ((1:ℕ) : ℝ)

private theorem dissipation_ae {v : ℝ → H1}
    (he : (fun s => (v s).val) =ᵐ[μ] u) :
    (fun s => dissipation (u s)) =ᵐ[μ] fun s => ‖v s‖ ^ 2 - ‖u s‖ ^ 2 := by
  filter_upwards [he] with s hs
  rw [← hs]
  have h := SobolevNorm.hsNorm_one_sq (SobolevNorm.memHs 1 (v s))
  rw [ForceBochner.norm_eq,mul_pow] at h
  have heq := mul_left_cancel₀ (pow_ne_zero 2 period_pos.ne') h
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans heq.symm))

private theorem dissipation_eq {v : ℝ → H1}
    (hv : MemLp v 2 μ) (hu : MemLp u 2 μ) (he : (fun s => (v s).val) =ᵐ[μ] u) :
    (∫ s, dissipation (u s) ∂μ) = ‖hv.toLp v‖ ^ 2 - ‖hu.toLp u‖ ^ 2 := by
  rw [norm_sq,norm_sq,integral_congr_ae (dissipation_ae he)]
  exact integral_sub ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)

theorem memLp_of_energy (hm : MemL2Hs 1 T u) : MemLp u 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hm
  apply hv.mono hm.1
  filter_upwards [he] with s hs
  rw [← hs]
  exact underlying_norm_le _ (Nat.cast_nonneg _) _

theorem dissipation_integrable (hm : MemL2Hs 1 T u) :
    IntegrableOn (fun t => dissipation (u t)) (Icc 0 T) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hm
  have hu := memLp_of_energy hm
  exact (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).sub
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)).congr
    (dissipation_ae he).symm

/-- Both energy integrals converge at every prescribed time. H¹ convergence
already gives the necessary space-time L² convergence. -/
theorem tendsto_integrals
    (hmₙ : ∀ n, MemL2Hs 1 T (uₙ n)) (hm : MemL2Hs 1 T u)
    (hlim : Tendsto (fun n => ∫ s in Icc 0 T, hsNorm 1 (uₙ n s - u s) ^ 2) atTop (𝓝 0))
    (hf : ∀ n, MemLp (hₙ n) 2 (volume.restrict (Icc 0 T)))
    (hf' : MemLp h 2 (volume.restrict (Icc 0 T)))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖hₙ n s - h s‖ ^ 2) atTop (𝓝 0))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, dissipation (uₙ n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, dissipation (u s))) ∧
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, pairing (hₙ n s) (uₙ n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, pairing (h s) (u s))) := by
  choose vₙ hvₙ heₙ using fun n => ForceBochner.memL2Hs_iff.mp (hmₙ n)
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hm
  have huv : Tendsto (fun n => ∫ s in Icc 0 T, ‖vₙ n s - v s‖ ^ 2) atTop (𝓝 0) := by
    have h := hlim.div_const (period ^ 2)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with n
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [heₙ n,he] with s hs hs'
    rw [← hs,← hs']
    change hsNorm 1 (vₙ n s - v s).val ^ 2 / _ = _
    rw [ForceBochner.norm_eq,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 period_pos.ne')]
  have huₙ := fun n => memLp_of_energy (hmₙ n)
  have hu := memLp_of_energy hm
  have huu : Tendsto (fun n => ∫ s in Icc 0 T, ‖uₙ n s - u s‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds huv
      (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
    intro n
    have hs := (huₙ n).sub hu
    have hs' := (hvₙ n).sub hv
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs)
      ((memLp_two_iff_integrable_sq_norm hs'.aestronglyMeasurable).mp hs') ?_
    filter_upwards [heₙ n,he] with s h₁ h₂
    simp only [← h₁,← h₂]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (underlying_norm_le _ (Nat.cast_nonneg _) (vₙ n s - v s)) 2
  have hu' := tendsto_toLp huₙ hu huu ht.2
  have hv' := tendsto_toLp hvₙ hv huv ht.2
  have hh' := tendsto_toLp hf hf' hh ht.2
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right ht.2)
  simp only [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  constructor
  · rw [dissipation_eq (hv.mono_measure hμ) (hu.mono_measure hμ) (he.filter_mono (ae_mono hμ))]
    apply ((hv'.norm.pow 2).sub (hu'.norm.pow 2)).congr'
    filter_upwards with n
    exact (dissipation_eq ((hvₙ n).mono_measure hμ) ((huₙ n).mono_measure hμ)
      ((heₙ n).filter_mono (ae_mono hμ))).symm
  · rw [power_eq (hf'.mono_measure hμ) (hu.mono_measure hμ)]
    apply (Complex.continuous_re.continuousAt.tendsto.comp (hh'.inner (𝕜 := ℂ) hu')).congr'
    filter_upwards with n
    exact (power_eq ((hf n).mono_measure hμ) ((huₙ n).mono_measure hμ)).symm

/-- Passage to the limit in the integrated energy law, including the
initial kinetic energy. -/
theorem balance (hsol : ∀ n, Solution ν T (uₙ n 0) (hₙ n) (uₙ n))
    (hu : TendstoUniformlyOn uₙ u atTop (Icc 0 T))
    (hf : ∀ n, MemLp (hₙ n) 2 (volume.restrict (Icc 0 T)))
    (hf' : MemLp h 2 (volume.restrict (Icc 0 T)))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖hₙ n s - h s‖ ^ 2) atTop (𝓝 0))
    (hm : MemL2Hs 1 T u)
    (hlim : Tendsto (fun n => ∫ s in Icc 0 T, hsNorm 1 (uₙ n s - u s) ^ 2) atTop (𝓝 0))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 + 2 * ν * (∫ s in (0 : ℝ)..t, dissipation (u s)) =
      ‖u 0‖ ^ 2 + 2 * (∫ s in (0 : ℝ)..t, pairing (h s) (u s)) := by
  obtain ⟨hd,hp⟩ := tendsto_integrals (fun n => (hsol n).energy_class) hm hlim hf hf' hh ht
  have hu₀ := hu.tendsto_at (left_mem_Icc.mpr (ht.1.trans ht.2))
  exact tendsto_nhds_unique_of_eventuallyEq
    (((hu.tendsto_at ht).norm.pow 2).add (hd.const_mul (2 * ν)))
    ((hu₀.norm.pow 2).add (hp.const_mul 2))
    (Eventually.of_forall (fun n => (hsol n).balance t ht))

end ControlFoundations.EnergyLimit
