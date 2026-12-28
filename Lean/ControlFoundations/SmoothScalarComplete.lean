module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothScalarTopology
public import FlowAnalysis.SmoothSobolevLimit
public import FlowAnalysis.PhysicalTrajectoryUniqueness
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Completeness of the periodic scalar test space

A Cauchy sequence converges at every integer Sobolev order. These limits
have the same underlying L² field and hence determine a smooth periodic
field. Point evaluation at order two shows that its second component
vanishes, giving a scalar limit. Countability of the seminorms then gives
a compatible complete metric.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothScalarTopology

open Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalSobolevLowering
open AdjointScalar SmoothSobolevLimit
open scoped Topology Uniformity

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 150000

scoped instance (priority := high) scalarUniform : UniformSpace (↥scalars) :=
  IsTopologicalAddGroup.rightUniformSpace _

scoped instance (priority := high) isUniform : IsUniformAddGroup (↥scalars) :=
  isUniformAddGroup_of_addCommGroup

scoped instance (priority := high) uniformityCountable :
    (𝓤 (↥scalars)).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

private def toSpace (m : ℕ) : scalars →L[ℝ] Space m :=
  ⟨(ofSmooth m).comp encode, continuous_of_bound ((ofSmooth m).comp encode) m 1 zero_le_one
    (fun q => by rw [one_mul]; exact le_rfl)⟩

private theorem toSpace_apply (m : ℕ) (q : scalars) :
    toSpace m q = ofSmooth m (encode q) := rfl

private theorem cauchy_limit (q : ℕ → scalars) (hq : CauchySeq q) :
    ∃ v : SmoothField, ∀ m : ℕ,
      Tendsto (fun i => realize m (encode (q i))) atTop (𝓝 (realize m v)) := by
  have hex (m : ℕ) := cauchySeq_tendsto_of_complete
    ((toSpace m).uniformContinuous.comp_cauchySeq hq)
  choose w hw using hex
  have ht (m : ℕ) : Tendsto (fun i => realize m (encode (q i))) atTop (𝓝 (w m).val) := by
    have h := ((ambient m).continuous.tendsto _).comp (hw m)
    simpa only [Function.comp_def,toSpace_apply,ambient_apply,ofSmooth_coe] using h
  have hcoh (m : ℕ) : (w m).val.val = (w 0).val.val := by
    have hm := ((lowerNat 0 m (Nat.zero_le m)).continuous.tendsto _).comp (ht m)
    simp only [Function.comp_def,lowerNat_realize] at hm
    have he := tendsto_nhds_unique hm (ht 0)
    exact (lowerNat_underlying 0 m _ _).symm.trans (congrArg Subtype.val he)
  refine ⟨coherentField w hcoh,fun m => ?_⟩
  rw [realize_coherentField]
  exact ht m

/-- The smooth limit is still in the scalar image, by continuity of evaluation. -/
private theorem encode_first_limit (q : ℕ → scalars) (v : SmoothField)
    (h : Tendsto (fun i => realize 2 (encode (q i))) atTop (𝓝 (realize 2 v))) :
    encode (first v) = v := by
  apply Subtype.ext
  funext x
  have hc : Tendsto (fun i => (encode (q i) : AdjointScalar.Plane → AdjointScalar.Plane) x) atTop
      (𝓝 ((v : AdjointScalar.Plane → AdjointScalar.Plane) x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hd := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul SobolevProduct.embeddingConstant
    rw [mul_zero] at hd
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hd
    rw [← map_sub]
    exact PhysicalTrajectoryUniqueness.physical_norm_le_H2
      (encode (q i) - v : SmoothField) (smooth _) (periodic _) x
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ((v : AdjointScalar.Plane → AdjointScalar.Plane) x).2) :=
    (continuous_snd.tendsto _).comp hc
  exact Prod.ext rfl (tendsto_nhds_unique tendsto_const_nhds hz)

scoped instance (priority := high) complete : CompleteSpace (↥scalars) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro q hq
  obtain ⟨v,hv⟩ := cauchy_limit q hq
  have he := encode_first_limit q v (hv 2)
  refine ⟨first v,(withSeminorms.tendsto_nhds _ _).mpr ?_⟩
  intro m ε hε
  simp only [p_apply,map_sub,he,← dist_eq_norm]
  exact Metric.tendsto_nhds.mp (hv m) ε hε

theorem completely_metrizable : TopologicalSpace.IsCompletelyMetrizableSpace (↥scalars) :=
  TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable

end ControlFoundations.SmoothScalarTopology
