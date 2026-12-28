module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyCompletion
public import ControlFoundations.PhysicalObservations

/-!
# Higher Sobolev regularity of energy limits

The uniform higher-order limit agrees at every time with the physical
energy limit. For the next order only a space-time bound is needed.
Finite Fourier sums pass to the limit before Fatou's lemma is applied.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SobolevLimit

open Set MeasureTheory Filter FlowAnalysis Registry RealSmoothSobolev PhysicalObservations
open scoped Topology ENNReal

attribute [local irreducible] TorusSobolev.HasOrder

variable {a T : ℝ}

/-- Uniform Cauchy convergence in the unit-cell topology gives a continuous
representative at physical period 2π throughout the closed subinterval. -/
theorem complete (m : ℕ) (ha : 0 ≤ a) (w : ℕ → ℝ → SmoothField) {u : ℝ → L2}
    (hc : ∀ n, ContinuousOn (fun t => realize m (w n t)) (Icc a T))
    (hC : UniformCauchySeqOn (fun n t => realize m (w n t)) atTop (Icc a T))
    (hu : TendstoUniformlyOn (fun n t => physical (w n t)) u atTop (Icc 0 T)) :
    ∃ v : ℝ → PeriodRealSobolev.Space period_pos (m : ℝ),
      ContinuousOn v (Icc a T) ∧ (∀ t ∈ Icc a T, (v t).val = u t) ∧
      TendstoUniformlyOn (fun n t => PeriodRealSobolev.rescale period_pos (m : ℝ)
        (realize m (w n t))) v atTop (Icc a T) := by
  let : CompleteSpace (TorusSobolev.Sobolev (m : ℝ)) :=
    TorusSobolev.completeSpace_of_nonneg (Nat.cast_nonneg m)
  let V := fun t => limUnder atTop (fun n => realize m (w n t))
  have hv : TendstoUniformlyOn (fun n t => realize m (w n t)) V atTop (Icc a T) :=
    hC.tendstoUniformlyOn_of_tendsto fun t ht => (hC.cauchySeq ht).tendsto_limUnder
  let J := PeriodRealSobolev.rescale period_pos (m : ℝ)
  refine ⟨J ∘ V,J.continuous.comp_continuousOn
    (hv.continuousOn (Eventually.of_forall hc).frequently),?_,
    J.uniformContinuous.comp_tendstoUniformlyOn hv⟩
  intro t ht
  change realization m (V t) = u t
  exact tendsto_nhds_unique_of_eventuallyEq
    (((realization m).continuous.tendsto _).comp (hv.tendsto_at ht))
    (hu.tendsto_at (Icc_subset_Icc_left ha ht))
    (Eventually.of_forall (fun n => realization_realize m (w n t)))

theorem continuous_term (r : ℕ) (k : ℤ × ℤ) : Continuous (fun z => hsTerm r z k) := by
  have h : Continuous SobolevNorm.modes :=
    TorusFourier.fourier.continuous.comp (PeriodL2.pullback period_pos).continuous
  have h' : Continuous (fun z => SobolevNorm.modes z (SobolevNorm.frequency k)) :=
    (lp.evalCLM ℂ (fun _ : FourierLeray.Frequency => FourierLeray.Coefficient) 2
      (SobolevNorm.frequency k)).continuous.comp h
  simp only [hsTerm,← SobolevNorm.modes_sq]
  exact continuous_const.mul (h'.norm.pow 2)

private theorem term_nonneg (r : ℕ) (z : L2) : 0 ≤ hsTerm r z := by
  intro k
  rw [Pi.zero_apply,SobolevNorm.term_eq]
  exact sq_nonneg _

private theorem sq (r : ℕ) (z : L2) :
    hsNorm r z ^ 2 = period ^ 2 * ∑' k, hsTerm r z k := by
  rw [hsNorm,mul_pow,Real.sq_sqrt (tsum_nonneg (term_nonneg r z))]

/-- A pointwise lower bound on the liminf, with summability of the limiting
Fourier series established whenever this liminf is finite. -/
theorem lower {z : ℕ → L2} {x : L2} (r : ℕ) (hz : ∀ n, MemHs r (z n))
    (h : Tendsto z atTop (𝓝 x))
    (hb : liminf (fun n => ENNReal.ofReal (hsNorm r (z n) ^ 2)) atTop ≠ ∞) :
    MemHs r x ∧ ENNReal.ofReal (hsNorm r x ^ 2) ≤
      liminf (fun n => ENNReal.ofReal (hsNorm r (z n) ^ 2)) atTop := by
  let b := liminf (fun n => ENNReal.ofReal (hsNorm r (z n) ^ 2)) atTop
  have hp := sq_pos_of_pos period_pos
  have hsum : ∀ s : Finset (ℤ × ℤ), ∑ k ∈ s, hsTerm r x k ≤ b.toReal / period ^ 2 := by
    intro s
    rw [le_div_iff₀ hp,mul_comm,← ENNReal.ofReal_le_iff_le_toReal hb]
    have hs : Continuous (fun y => ENNReal.ofReal (period ^ 2 * ∑ k ∈ s, hsTerm r y k)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul
        (continuous_finsetSum s (fun k _ => continuous_term r k)))
    rw [← ((hs.tendsto x).comp h).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards with n
    apply ENNReal.ofReal_le_ofReal
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum s (fun k _ => term_nonneg r (z n) k) (hz n)) hp.le
  refine ⟨summable_of_sum_le (term_nonneg r x) hsum,?_⟩
  rw [sq,ENNReal.ofReal_le_iff_le_toReal hb,mul_comm]
  exact (le_div_iff₀ hp).mp (Real.tsum_le_of_sum_le (term_nonneg r x) hsum)

/-- Fatou's lemma for the ordinary-volume Sobolev norm, at every integer
order. The only pointwise convergence assumption is spatial L² convergence. -/
theorem fatou_ae {μ : Measure ℝ} (r : ℕ) {f : ℕ → ℝ → L2} {u : ℝ → L2}
    (hm : AEStronglyMeasurable u μ)
    (hf : ∀ n, ∀ᵐ t ∂μ, MemHs r (f n t))
    (hi : ∀ n, Integrable (fun t => hsNorm r (f n t) ^ 2) μ)
    (hu : ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop (𝓝 (u t)))
    {B : ℝ} (hb : ∀ n, (∫ t, hsNorm r (f n t) ^ 2 ∂μ) ≤ B) :
    (∀ᵐ t ∂μ, MemHs r (u t)) ∧ Integrable (fun t => hsNorm r (u t) ^ 2) μ ∧
      (∫ t, hsNorm r (u t) ^ 2 ∂μ) ≤ B := by
  let G := fun n t => ENNReal.ofReal (hsNorm r (f n t) ^ 2)
  let g := fun t => liminf (fun n => G n t) atTop
  have hg : ∀ n, AEMeasurable (G n) μ :=
    fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hgb : (∫⁻ t, g t ∂μ) ≤ ENNReal.ofReal B := by
    refine (lintegral_liminf_le' hg).trans (liminf_le_of_frequently_le ?_)
    apply Eventually.frequently
    filter_upwards with n
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hfin := ae_lt_top' (AEMeasurable.liminf hg)
    (hgb.trans_lt ENNReal.ofReal_lt_top).ne
  have hlim : ∀ᵐ t ∂μ, MemHs r (u t) ∧ ENNReal.ofReal (hsNorm r (u t) ^ 2) ≤ g t := by
    filter_upwards [hfin,hu,ae_all_iff.mpr hf] with t ht ht' hs
    exact lower r hs ht' ht.ne
  have hsm : AEMeasurable (fun t => ∑' k, hsTerm r (u t) k) μ :=
    AEMeasurable.tsum (fun k =>
      ((continuous_term r k).comp_aestronglyMeasurable hm).aemeasurable)
  have hmeas : AEStronglyMeasurable (fun t => hsNorm r (u t) ^ 2) μ :=
    ((aemeasurable_const.mul hsm.sqrt).pow_const 2).aestronglyMeasurable
  have hp : 0 ≤ᵐ[μ] fun t => hsNorm r (u t) ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have hi' := (lintegral_mono_ae (hlim.mono (fun _ hx => hx.2))).trans hgb
  have hB := (integral_nonneg (fun t => sq_nonneg (hsNorm r (f 0 t)))).trans (hb 0)
  refine ⟨hlim.mono (fun _ hx => hx.1),
    ⟨hmeas,(hasFiniteIntegral_iff_ofReal hp).mpr (hi'.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hmeas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi').trans_eq (ENNReal.toReal_ofReal hB)

theorem hsNorm_physical (r : ℕ) (w : SmoothField) :
    hsNorm r (physical w) = period ^ 2 * ‖realize r w‖ := by
  rw [← realization_realize r]
  change hsNorm r (PeriodRealSobolev.rescale period_pos (r : ℝ) (realize r w)).val = _
  rw [ForceBochner.norm_eq,PeriodRealSobolev.norm_rescale,pow_two,mul_assoc]

/-- In particular a uniform integral estimate for smooth approximations
in the normalized cell yields physical space-time regularity. -/
theorem fatou (r : ℕ) (ha : 0 ≤ a) (w : ℕ → ℝ → SmoothField) {u : ℝ → L2}
    (hc : ∀ n, ContinuousOn (fun t => realize r (w n t)) (Icc a T))
    (hu : TendstoUniformlyOn (fun n t => physical (w n t)) u atTop (Icc 0 T))
    {B : ℝ} (hb : ∀ n, (∫ t in Icc a T, ‖realize r (w n t)‖ ^ 2) ≤ B) :
    (∀ᵐ t ∂volume.restrict (Icc a T), MemHs r (u t)) ∧
      IntegrableOn (fun t => hsNorm r (u t) ^ 2) (Icc a T) ∧
      (∫ t in Icc a T, hsNorm r (u t) ^ 2) ≤ period ^ 4 * B := by
  have hu' := hu.mono (show Icc a T ⊆ Icc 0 T from Icc_subset_Icc_left ha)
  have hc' : ∀ n, ContinuousOn (fun t => physical (w n t)) (Icc a T) := by
    intro n
    simpa only [Function.comp_def,realization_realize] using
      (realization r).continuous.comp_continuousOn (hc n)
  have hm := (hu'.continuousOn (Eventually.of_forall hc').frequently).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  refine fatou_ae (f := fun n t => physical (w n t)) r hm ?_ ?_ ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro t
    rw [← realization_realize r]
    exact SobolevNorm.memHs r (PeriodRealSobolev.rescale period_pos (r : ℝ) (realize r (w n t)))
  · intro n
    simp only [hsNorm_physical]
    exact ((continuousOn_const.mul (hc n).norm).pow 2).integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hu'.tendsto_at ht
  · intro n
    simp only [hsNorm_physical,mul_pow,← pow_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb n) (pow_nonneg period_pos.le _)

end ControlFoundations.SobolevLimit
