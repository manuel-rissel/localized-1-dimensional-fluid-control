module

public import Boundary.ForcedSequence
public import PDE.Analysis.WeakCompactness

/-!
# Recovering a weak velocity limit from bounded vorticities

Weak compactness in the scalar vorticity space and the continuous inverse
of curl give a weak limit in the velocity graph. The values of the graph
limit are fixed by the strong convergence of the velocities. Lower
semicontinuity keeps the original bound on the vorticity.

Adapted under Apache-2.0. See NOTICE for attribution.
The argument separates the operator bounds from the strong convergence step.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory PDE.Analysis.WeakCompactness
open scoped Topology

private theorem weak_reconstruction {E W V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : E →L[ℝ] W) (R : W →L[ℝ] E) (P : E →L[ℝ] V)
    (hR : ∀ x, R (C x) = x) (hC : ∀ y, C (R y) = y)
    (u : ℕ → E) {M : ℝ} (hb : ∀ n, ‖C (u n)‖ ≤ M)
    (v : V) (hv : Tendsto (fun n => P (u n)) atTop (𝓝 v)) :
    ∃ (w : E) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧ P w = v ∧ ‖C w‖ ≤ M ∧
      ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (u n)) U (𝓝 (L w)) := by
  have hbounded : Bornology.IsBounded (range (fun n => C (u n))) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨M,by rintro _ ⟨n,rfl⟩; exact hb n⟩
  obtain ⟨y,U,hU,hy⟩ := exists_ultrafilter_tendsto_weak_of_isBounded_range_filter
    atTop _ hbounded
  have hw (L : E →L[ℝ] ℝ) : Tendsto (fun n => L (u n)) U (𝓝 (L (R y))) := by
    simpa only [LinearEquiv.symm_apply_apply,ContinuousLinearMap.comp_apply,hR] using
      tendsto_evaluation hy (L.comp R)
  refine ⟨R y,U,hU,?_,?_,hw⟩
  · apply ext_inner_left ℝ
    intro z
    exact tendsto_nhds_unique (hw ((innerSL ℝ z).comp P))
      (((innerSL ℝ z).continuous.tendsto v).comp (hv.mono_left hU))
  · rw [hC]
    exact norm_le_of_tendsto_of_norm_le hy (Eventually.of_forall hb)

variable {Ω Γ : Set Plane}

set_option maxHeartbeats 1200000 in
theorem Domain.weak_modes (h : Domain Ω Γ) {μ : Measure ℝ} (u : ℕ → Lp (X Ω) 2 μ)
    {M : ℝ} (hb : ∀ n, ‖(curl Ω).compLpL 2 μ (u n)‖ ≤ M)
    (v : Lp (H Ω) 2 μ)
    (hv : Tendsto (fun n => (val Ω).compLpL 2 μ (u n)) atTop (𝓝 v)) :
    ∃ (w : Lp (X Ω) 2 μ) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      (val Ω).compLpL 2 μ w = v ∧ ‖(curl Ω).compLpL 2 μ w‖ ≤ M ∧
      ∀ L : Lp (X Ω) 2 μ →L[ℝ] ℝ, Tendsto (fun n => L (u n)) U (𝓝 (L w)) := by
  let R := (reconstruction h.curl_bijective).toContinuousLinearMap
  refine weak_reconstruction ((curl Ω).compLpL 2 μ) (R.compLpL 2 μ)
    ((val Ω).compLpL 2 μ) ?_ ?_ u (M := M) ?_ v ?_
  · intro x
    apply Lp.ext
    filter_upwards [R.coeFn_compLpL ((curl Ω).compLpL 2 μ x),(curl Ω).coeFn_compLpL x]
      with t ht hc
    rw [ht,hc]
    exact reconstruction_curl h.curl_bijective _
  · intro y
    apply Lp.ext
    filter_upwards [(curl Ω).coeFn_compLpL (R.compLpL 2 μ y),R.coeFn_compLpL y]
      with t ht hr
    rw [ht,hr]
    exact curl_reconstruction h.curl_bijective _
  · exact hb
  · exact hv

end LocalizedBoundary
