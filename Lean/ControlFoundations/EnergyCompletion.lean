module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SolutionLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Completion of Cauchy trajectories

The uniform limit and the Bochner limit represent the same function
almost everywhere. A subsequence of the Bochner approximations identifies
the two limits, and the resulting strong convergence holds for the full
sequence.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyLimit

open Set Filter MeasureTheory FlowAnalysis Registry PeriodRealSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {r : ℕ} {T : ℝ} {uₙ : ℕ → ℝ → L2}

theorem hs_distance {μ : Measure ℝ} {u w : ℝ → L2}
    {v z : ℝ → Space period_pos (r : ℝ)} (hv : MemLp v 2 μ) (hz : MemLp z 2 μ)
    (hu : (fun s => (v s).val) =ᵐ[μ] u) (hw : (fun s => (z s).val) =ᵐ[μ] w) :
    (∫ s, hsNorm r (u s - w s) ^ 2 ∂μ) = period ^ 2 * ‖hv.toLp v - hz.toLp z‖ ^ 2 := by
  rw [← MemLp.toLp_sub,norm_sq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu,hw] with s hs hs'
  rw [← hs,← hs']
  change hsNorm r (v s - z s).val ^ 2 = _
  rw [ForceBochner.norm_eq,mul_pow]
  rfl

/-- A common limit in the uniform L² topology and the space-time Hʳ
energy topology. This also applies without time continuity of the approximations. -/
theorem complete (hm : ∀ n, MemL2Hs r T (uₙ n))
    (hc : UniformCauchySeqOn uₙ atTop (Icc 0 T))
    (he : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc 0 T, hsNorm r (uₙ n s - uₙ k s) ^ 2) < ε) :
    ∃ u : ℝ → L2, TendstoUniformlyOn uₙ u atTop (Icc 0 T) ∧ MemL2Hs r T u ∧
      Tendsto (fun n => ∫ s in Icc 0 T, hsNorm r (uₙ n s - u s) ^ 2) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc (0:ℝ) T)
  let u := fun s => limUnder atTop (fun n => uₙ n s)
  have hu : TendstoUniformlyOn uₙ u atTop (Icc 0 T) :=
    hc.tendstoUniformlyOn_of_tendsto fun s hs => (hc.cauchySeq hs).tendsto_limUnder
  choose vₙ hvₙ heₙ using fun n => ForceBochner.memL2Hs_iff.mp (hm n)
  let V := fun n => (hvₙ n).toLp (vₙ n)
  have hV : CauchySeq V := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hp := sq_pos_of_pos period_pos
    obtain ⟨N,hN⟩ := he (period ^ 2 * ε ^ 2) (by positivity)
    refine ⟨N,?_⟩
    intro n hn k hk
    have h := hN n hn k hk
    rw [hs_distance (hvₙ n) (hvₙ k) (heₙ n) (heₙ k)] at h
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h hp.le)
  let : CompleteSpace (Space period_pos (r : ℝ)) :=
    completeSpace_of_nonneg _ (Nat.cast_nonneg _)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hV
  obtain ⟨k,hk,hka⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hrep : ∀ᵐ s ∂μ, ∀ n, (V n s).val = uₙ n s := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [(hvₙ n).coeFn_toLp,heₙ n] with s hs hs'
    exact (congrArg (fun w : Space period_pos (r : ℝ) => w.val) hs).trans hs'
  have hvu : (fun s => (v s).val) =ᵐ[μ] u := by
    filter_upwards [hrep,hka,ae_restrict_mem measurableSet_Icc] with s hs hks ht
    let J := inclusion period_pos (r : ℝ) (Nat.cast_nonneg r)
    exact tendsto_nhds_unique_of_eventuallyEq ((J.continuous.tendsto _).comp hks)
      ((hu.tendsto_at ht).comp hk.tendsto_atTop) (Eventually.of_forall fun n => hs (k n))
  refine ⟨u,hu,ForceBochner.memL2Hs_iff.mpr ⟨_,(Lp.memLp v),hvu⟩,?_⟩
  have h := (((hv.sub tendsto_const_nhds).norm.pow 2).const_mul (period^2) :
    Tendsto (fun n => period^2 * ‖V n - v‖^2) atTop (𝓝 (period^2 * ‖v - v‖^2)))
  rw [sub_self,_root_.norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [hs_distance (hvₙ n) (Lp.memLp v) (heₙ n) hvu,Lp.toLp_coeFn]

end ControlFoundations.EnergyLimit
