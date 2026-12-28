module

public import Boundary.Hodge
public import Planar.InletProof.LineDensity

/-! # Velocity observations as Dirichlet tests -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ContinuousLinearMap

/-- Pairing with a continuous velocity observation after curl inversion
is pairing with an H¹₀ scalar. The construction uses the completion of
the gradients of compactly supported smooth tests. -/
theorem dual_scalar (dom : Domain Ω Γ) (L : H Ω →L[ℝ] ℝ) :
    ∃ z : Scalar Ω, ∃ G : H Ω, DirichletGraph z G ∧
      ∀ w : Scalar Ω, L (val Ω (reconstruction dom.curl_bijective w)) = -⟪z,w⟫_ℝ := by
  let D := testGrad Ω
  let W := D.range.topologicalClosure
  have : IsClosed (W : Set (H Ω)) := D.range.isClosed_topologicalClosure
  have : CompleteSpace W := IsClosed.completeSpace_coe
  obtain ⟨T,hT,_⟩ := compact_inverse D (TestSpace Ω).subtypeₗᵢ
    (compact_test_image dom.isOpen dom.bounded)
  have hgraph (v : W) : DirichletGraph (T v) v.val := by
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (completed_dense D v)
    choose q hq using hw
    have he : (fun n => completed D (q n)) = w := funext hq
    rw [← he] at hw'
    refine ⟨q, ?_, W.subtypeL.continuous.continuousAt.tendsto.comp hw'⟩
    exact (T.continuous.continuousAt.tendsto.comp hw').congr (fun n => hT (q n))
  let F := (L.comp (turnField Ω)).comp W.subtypeL
  let u := (InnerProductSpace.toDual ℝ W).symm F
  refine ⟨T u,u.val,hgraph u,?_⟩
  intro w
  let v : W := -(adjoint T w)
  have hw : WeakPoisson w (T v) v.val := by
    refine ⟨hgraph v,fun q => ?_⟩
    change ⟪completed D q, -(adjoint T w)⟫_ℝ = _
    rw [inner_neg_right, adjoint_inner_right,hT]
    rfl
  have hK : val Ω (reconstruction dom.curl_bijective w) = turnField Ω v.val := by
    obtain ⟨Q,hQ⟩ := h2_of_smooth dom.isOpen dom.bounded dom.smooth _ _ _ hw
    have ht : turnField Ω (Q.val 0) ∈ Solenoidal Ω := by
      rw [hQ]
      exact hw.graph.zeroTrace.tangent
    let x : X Ω := ⟨turnJet Q.val, turnJet_mem Q.property,ht⟩
    have hΔ := laplacian_ae dom.isOpen Q w (by rw [hQ]; exact hw.test)
    have hcurl : curl Ω x = w := by
      apply Lp.ext
      filter_upwards [curlJet_ae Ω x.val,turnField_ae (Q.val 1),turnField_ae (Q.val 2),hΔ]
        with p hp h₁ h₂ hω
      refine hp.trans ?_
      change turnField Ω (Q.val 1) p 1 - turnField Ω (Q.val 2) p 0 = _
      rw [h₁,h₂,turn_one,turn_zero,sub_neg_eq_add,hω]
    rw [← hcurl,reconstruction_curl]
    exact congrArg (turnField Ω) hQ
  rw [hK,← (hgraph u).energy_test hw]
  change F v = ⟪(InnerProductSpace.toDual ℝ W).symm F,v⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply]

end Planar.InletProof
