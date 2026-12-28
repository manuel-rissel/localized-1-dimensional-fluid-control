module
public import Boundary.BoundedMultiplier
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuity of the drift multiplier

The essential bound may depend on the input. To obtain continuity in
operator norm, use the closed graph theorem with values in the space of
multipliers. After evaluating at a fixed scalar, convergence in L² gives
a common subsequence converging almost everywhere in both factors of the
graph relation.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped Topology

/-- Passage to the limit in the graph of multiplication by a fixed scalar. -/
private theorem multiplier_limit {Ω : Set Plane} {z : Scalar Ω}
    {u v : ℕ → H Ω} {U V : H Ω} (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (he : ∀ n, ∀ᵐ x ∂volume.restrict Ω, v n x = z x • u n x) :
    ∀ᵐ x ∂volume.restrict Ω, V x = z x • U x := by
  obtain ⟨i, hi, h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨j, hj, h₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₁, h₂, ae_all_iff.mpr he] with x hx hy hxy
  exact tendsto_nhds_unique hy (((hx.comp hj.tendsto_atTop).const_smul (z x)).congr'
    (Eventually.of_forall fun n => (hxy (i (j n))).symm))

/-- If each output of a continuous linear map on vector L² is essentially
bounded, the associated multiplication operators depend continuously and
linearly on its input. -/
theorem multiplier_graph {Ω : Set Plane} (A : H Ω →L[ℝ] H Ω)
    (hb : ∀ v : H Ω, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖A v x‖ ≤ C) :
    ∃ M : H Ω →L[ℝ] (Scalar Ω →L[ℝ] H Ω),
      ∀ v : H Ω, ∀ z : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, M v z x = z x • A v x := by
  choose B hB using fun v => bounded_multiplier (hb v)
  have ha (u v : H Ω) : B (u + v) = B u + B v := by
    apply ContinuousLinearMap.ext
    intro z
    rw [add_apply]
    apply Lp.ext
    filter_upwards [hB (u + v) z, hB u z, hB v z, Lp.coeFn_add (A u) (A v),
      Lp.coeFn_add (B u z) (B v z)] with x h hu hv hA he
    rw [h, map_add, hA, he, Pi.add_apply, Pi.add_apply, hu, hv, smul_add]
  have hs (c : ℝ) (u : H Ω) : B (c • u) = c • B u := by
    apply ContinuousLinearMap.ext
    intro z
    rw [smul_apply]
    apply Lp.ext
    filter_upwards [hB (c • u) z, hB u z, Lp.coeFn_smul c (A u),
      Lp.coeFn_smul c (B u z)] with x h hu hA he
    rw [h, map_smul, hA, he, Pi.smul_apply, Pi.smul_apply, hu, smul_comm]
  let L : H Ω →ₗ[ℝ] (Scalar Ω →L[ℝ] H Ω) := ⟨⟨B, ha⟩, hs⟩
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) ?_, hB⟩
  intro u v D hu hD
  apply ContinuousLinearMap.ext
  intro z
  have hc : Continuous (fun M : Scalar Ω →L[ℝ] H Ω => M z) :=
    continuous_id.clm_apply continuous_const
  have he := multiplier_limit (z := z) ((A.continuous.tendsto _).comp hu)
    ((hc.tendsto _).comp hD) (fun n => hB (u n) z)
  exact Lp.ext (EventuallyEq.trans he (EventuallyEq.symm (hB v z)))

end LocalizedBoundary
