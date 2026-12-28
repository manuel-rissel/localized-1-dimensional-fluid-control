module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Limit
public import FlowAnalysis.GlobalVectorCalculus

/-! # Testing the concentration limit in the shrinking lens argument

Uniform convergence of second derivatives gives uniform convergence of
the curl of the stress divergence. All these scalar tests vanish outside
one compact ball, so a locally integrable dual field suffices.
-/

@[expose] public noncomputable section
namespace Planar.Overlap

open Filter Set MeasureTheory FlowAnalysis FlowAnalysis.Concentration
open FlowAnalysis.PhysicalStress (stressDivergence stressDivergence_contDiff
  directionalWord_stressDivergence_second directionalWord_stressDivergence_first
  tendstoUniformly_stressDivergence_first tendstoUniformly_stressDivergence_second)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology
set_option maxHeartbeats 800000

variable {s : ℝ} {n : Plane} {φ H : Plane → ℝ}

theorem curl_div_uniform (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) :
    TendstoUniformly (fun t => planarCurl (stressDivergence (average s n t φ)))
      (planarCurl (stressDivergence (target n φ))) (𝓝[<] s) := by
  have ha := average_smooth hn hc hφ s
  have hp (j : Entry) : ContDiff ℝ ∞ (target n φ j) := hφ.mul contDiff_const
  have he := derivative_uniform hn hs hc hφ
  exact (tendstoUniformly_stressDivergence_second ha hp he [(1,0)]).sub
    (tendstoUniformly_stressDivergence_first ha hp he [(0,1)])

private theorem curl_div_zero {F : Entry → Plane → ℝ} (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (x : Plane) (hx : ∀ j vs, directionalWord vs (F j) x = 0) :
    planarCurl (stressDivergence F) x = 0 := by
  change directionalWord [(1,0)] (fun y => (stressDivergence F y).2) x -
    directionalWord [(0,1)] (fun y => (stressDivergence F y).1) x = 0
  rw [directionalWord_stressDivergence_second hF,directionalWord_stressDivergence_first hF]
  simp only [hx,add_zero,sub_self]

private theorem dual_of_uniform {f : ℝ → Plane → ℝ} {g : Plane → ℝ} {B : ℝ}
    (hf : ∀ t, Continuous (f t)) (hg : Continuous g) (hi : LocallyIntegrable H volume)
    (hB : ∀ t x, B < ‖x‖ → f t x = 0) (hu : TendstoUniformly f g (𝓝[<] s)) :
    Tendsto (fun t => ∫ x, H x * f t x) (𝓝[<] s) (𝓝 (∫ x, H x * g x)) := by
  let E := Metric.closedBall (0 : Plane) B
  have hE : IsCompact E := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hE.exists_bound_of_continuousOn hg.continuousOn
  have hI : Integrable (E.indicator H) :=
    (integrable_indicator_iff hE.measurableSet).mpr (hi.integrableOn_isCompact hE)
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t => hi.aestronglyMeasurable.mul (hf t).aestronglyMeasurable)
    ?_ (hI.norm.mul_const (1+C)) ?_
  · filter_upwards [Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one] with t ht
    filter_upwards with x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have he := ht x
      rw [dist_comm,dist_eq_norm] at he
      exact (norm_le_norm_sub_add (f t x) (g x)).trans (add_le_add he.le (hC x hx))
    · have hx' : B < ‖x‖ := by simpa [E,Metric.mem_closedBall] using hx
      simp [indicator_of_notMem hx,hB t x hx']
  · exact Eventually.of_forall fun x => (tendsto_const_nhds (x := H x)).mul (hu.tendsto_at x)

/-- Limit of the pairing on the full plane, with no global growth bound on H. -/
theorem dual_limit (hn : sq n = 1) (hs : 0 < s) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hi : LocallyIntegrable H volume) :
    Tendsto (fun t => ∫ x, H x * planarCurl (stressDivergence (average s n t φ)) x)
      (𝓝[<] s) (𝓝 (∫ x, H x * planarCurl (stressDivergence (target n φ)) x)) := by
  obtain ⟨B,hB⟩ := common_support hn hs hc
  have hp (j : Entry) : ContDiff ℝ ∞ (target n φ j) := hφ.mul contDiff_const
  refine dual_of_uniform (B := B) (fun t => (planarCurl_contDiff
    (stressDivergence_contDiff (average_smooth hn hc hφ s t))).continuous)
    (planarCurl_contDiff (stressDivergence_contDiff hp)).continuous hi ?_
    (curl_div_uniform hn hs hc hφ)
  exact fun t x hx => curl_div_zero (average_smooth hn hc hφ s t) x
    (fun j vs => (hB j vs x hx).2 t)

end Planar.Overlap
