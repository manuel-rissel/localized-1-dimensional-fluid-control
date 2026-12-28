module
public import SingleControl.PoleLog

/-! # The regularized Laplacian annihilates harmonic functions vanishing at the pole -/

@[expose] public noncomputable section
namespace SingleControl.Pole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl FlowAnalysis.PlanarHarmonic
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {z : Plane}

open FlowAnalysis.LogarithmicParametrix (coordinateLaplacian_congr_germ
  truncatedLog truncatedLog_support_bound residual residual_support_bound)
open FlowAnalysis.PeriodizedLogarithmicDistribution (integral_translated_truncatedLog_laplacian)

theorem cutoff (dom : Domain Ω Γ) :
    ∃ q : Plane → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
      ∀ x ∈ closure Ω, q =ᶠ[𝓝 x] 1 := by
  obtain ⟨M,hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Plane => x) (closure Ω))
  let b : ContDiffBump (0 : Plane) :=
    ⟨|M|+1,|M|+2,by positivity,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,fun x hx => b.eventuallyEq_one_of_mem_ball ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact (hM x hx).trans_lt ((le_abs_self M).trans_lt (lt_add_one _))

theorem residual_cancel (dom : Domain Ω Γ) (hz : z ∈ Ω)
    {b : ContDiffBump (0 : Plane)} (hb : Metric.closedBall z b.rOut ⊆ Ω)
    {U : Switched.Stream} (hu : U.Harmonic Ω) (hu0 : U.ψ z = 0) :
    (∫ x in Ω,U.ψ x * residual b (x-z)) = 0 := by
  obtain ⟨q,hq,hk,he⟩ := cutoff dom
  let φ := q * U.ψ
  have heq (x : Plane) (hx : x ∈ Ω) : φ =ᶠ[𝓝 x] U.ψ := by
    filter_upwards [he x (subset_closure hx)] with y hy
    simp [φ,hy]
  have h := integral_translated_truncatedLog_laplacian b φ (hq.mul U.smooth) hk.mul_right (-z)
  simp only [← sub_eq_add_neg,neg_neg,(heq z hz).self_of_nhds,hu0,mul_zero,zero_add] at h
  have h₀ : (∫ x, truncatedLog b (x-z) * coordinateLaplacian φ x) = 0 := by
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    dsimp only [Pi.zero_apply]
    by_cases hn : truncatedLog b (x-z) = 0
    · rw [hn,zero_mul]
    have hx : x ∈ Ω := hb (by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact truncatedLog_support_bound b _ hn)
    rw [coordinateLaplacian_congr_germ (heq x hx),harmonic_eq hu hx,mul_zero]
  rw [h₀] at h
  have hi : (∫ x in Ω,residual b (x-z) * φ x) = 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans h.symm
    intro x hx
    apply mul_eq_zero_of_left
    exact by_contra fun hn => hx (hb (by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact residual_support_bound b _ hn))
  refine Eq.trans ?_ hi
  apply setIntegral_congr_fun dom.isOpen.measurableSet
  intro x hx
  dsimp only
  rw [(heq x hx).self_of_nhds,mul_comm]

end SingleControl.Pole
