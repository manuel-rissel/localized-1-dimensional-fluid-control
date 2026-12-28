module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.TransportDerivativeField

/-! # Two placements of the high norm in the transport product

For Y · ∇w the high norm is on Y. For Kw · ∇curl Y the high norm
is on curl Y. Both estimates give bounded bilinear extensions of the
same physical expression on smooth fields.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Convection

open FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense smooth periodic realize
  smoothEquiv inclusion inclusion_dense extendOperator extendOperator_ofSmooth)
open FlowSobolevGenerator (smoothGenerator)
open CoreTransportSobolev (planarSobolev transport_contDiff transport_periodic)
open SobolevProductEstimates hiding Plane
open scoped ContDiff

set_option maxHeartbeats 650000

def action (u : SmoothField) : SmoothField →ₗ[ℝ] SmoothField :=
  smoothGenerator ⟨u, smooth u, periodic u⟩

theorem action_apply (u v : SmoothField) (x : Plane) :
    (action u v).val x = fderiv ℝ v.val x (u.val x) := rfl

private theorem action_add (p q v : SmoothField) : action (p + q) v = action p v + action q v := by
  apply Subtype.ext
  funext x
  exact map_add (fderiv ℝ v.val x) _ _

private theorem action_smul (c : ℝ) (p v : SmoothField) : action (c • p) v = c • action p v := by
  apply Subtype.ext
  funext x
  exact map_smul (fderiv ℝ v.val x) _ _

private theorem extend_to_complete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℕ) (T : SmoothField →ₗ[ℝ] E)
    (C : ℝ) (ht : ∀ u, ‖T u‖ ≤ C * ‖realize a u‖) :
    ∃ B : Space a →L[ℝ] E, ∀ u, B (ofSmooth a u) = T u := by
  let D : RealSmoothSobolev.smoothImage a →L[ℝ] E :=
    (T.comp (smoothEquiv a).symm.toLinearMap).mkContinuous C (fun v => by
      change ‖T ((smoothEquiv a).symm v)‖ ≤ C * ‖v‖
      have heq : ofSmooth a ((smoothEquiv a).symm v) = inclusion a v :=
        congrArg (inclusion a) ((smoothEquiv a).apply_symm_apply v)
      simpa only [← RealSmoothSobolev.norm_ofSmooth, heq, (inclusion a).norm_map]
        using ht ((smoothEquiv a).symm v))
  refine ⟨D.extend (inclusion a).toContinuousLinearMap, fun u => ?_⟩
  have hi := D.extend_eq (e := (inclusion a).toContinuousLinearMap)
    (inclusion_dense a) (inclusion a).isometry.isUniformInducing (smoothEquiv a u)
  refine hi.trans ?_
  change T ((smoothEquiv a).symm (smoothEquiv a u)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem extend_bilinear (a b m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u v, ‖realize m (action u v)‖ ≤ C * ‖realize a u‖ * ‖realize b v‖) :
    ∃ B : Space a →L[ℝ] Space b →L[ℝ] Space m, ∀ u v,
      B (ofSmooth a u) (ofSmooth b v) = ofSmooth m (action u v) := by
  let E := fun u => extendOperator b m (action u)
    ⟨C * ‖realize a u‖, mul_nonneg hC (norm_nonneg _), hb u⟩
  have he (u v) : E u (ofSmooth b v) = ofSmooth m (action u v) := extendOperator_ofSmooth _ _ _ _ _
  let T : SmoothField →ₗ[ℝ] Space b →L[ℝ] Space m := {
    toFun := E
    map_add' := fun u w => by
      apply DFunLike.coe_injective
      apply (ofSmooth_dense b).equalizer (E _).continuous (E u + E w).continuous
      funext v
      simp only [Function.comp_apply, he, action_add, map_add, add_apply]
    map_smul' := fun c u => by
      apply DFunLike.coe_injective
      apply (ofSmooth_dense b).equalizer (E _).continuous (c • E u).continuous
      funext v
      simp only [Function.comp_apply, he, action_smul, map_smul, smul_apply] }
  have ht (u : SmoothField) : ‖T u‖ ≤ C * ‖realize a u‖ :=
    RealSmoothSobolev.extendOperator_opNorm_le _ _ _ _ _ (mul_nonneg hC (norm_nonneg _)) (hb u)
  obtain ⟨B,hB⟩ := extend_to_complete (E := Space b →L[ℝ] Space m) a T C ht
  refine ⟨B, fun u v => ?_⟩
  rw [hB]
  exact he u v

theorem left (m : ℕ) :
    ∃ B : Space (m+2) →L[ℝ] Space (m+1) →L[ℝ] Space m, ∀ u v,
      B (ofSmooth (m+2) u) (ofSmooth (m+1) v) = ofSmooth m (action u v) := by
  apply extend_bilinear _ _ _ (transportConstant m) (transportConstant_nonneg m)
  intro u v
  change ‖SmoothSobolev.ofSmoothVector m
    (SobolevLens.ofPeriodicPlanar (PhysicalStress.transport u v)
      (transport_contDiff (smooth u) (smooth v)) (transport_periodic (periodic u) (periodic v)))‖ ≤ _
  rw [ofPeriodicPlanar_transport]
  exact norm_quotientTransport_le _ _ _

theorem right (m : ℕ) :
    ∃ B : Space m →L[ℝ] Space (m+3) →L[ℝ] Space m, ∀ u v,
      B (ofSmooth m u) (ofSmooth (m+3) v) = ofSmooth m (action u v) := by
  apply extend_bilinear _ _ _ (2 * transportConstant m)
    (mul_nonneg (by norm_num) (transportConstant_nonneg m))
  intro u v
  change ‖SmoothSobolev.ofSmoothVector m
    (SobolevLens.ofPeriodicPlanar (PhysicalStress.transport u v)
      (transport_contDiff (smooth u) (smooth v)) (transport_periodic (periodic u) (periodic v)))‖ ≤ _
  rw [ofPeriodicPlanar_transport, mul_right_comm]
  exact SobolevBackgroundProduct.norm_quotientTransport_le_swap _ _ _

end Planar.Linearised.Periodic.Convection
