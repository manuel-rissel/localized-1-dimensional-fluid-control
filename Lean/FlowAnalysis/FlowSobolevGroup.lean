module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SobolevPullbackOperator
public import FlowAnalysis.PeriodicFlowTorusMeasure
public import FlowAnalysis.PeriodicFlowJoint

@[expose] public section

/-!
# Strongly continuous Sobolev pullback groups from actual periodic flows

A smooth real periodic divergence-free field supplies its already constructed
complete flow and proved Haar preservation. Pullback by that actual flow is
extended to the closed real Sobolev space. The group law, inverse, compact-time
operator bounds and strong continuity are conclusions. Continuity in operator
norm is neither assumed nor asserted.
-/

noncomputable section

namespace FlowAnalysis.FlowSobolevGroup

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier TorusSobolev
open PeriodicForwardFlow PeriodicFlowTorus RealSmoothSobolev

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def data (Z : Field) (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (t : ℝ) : SobolevWeightedPullback.Data where
  coefficient := fun _ => ContinuousLinearMap.id ℝ Plane
  transport := flow Z t
  coefficient_smooth := contDiff_const
  transport_smooth := (PeriodicFlowJoint.flow_contDiff Z).comp
    (contDiff_const.prodMk contDiff_id)
  coefficient_periodic := fun _ _ => rfl
  transport_equivariant := flow_shift Z t
  quotient := ⟨torusFlowHomeomorph Z t, (torusFlowHomeomorph Z t).continuous⟩
  quotient_lift := fun x => (torusFlow_toTorus Z t x).symm
  preserves_volume := PeriodicFlowTorusMeasure.torusFlow_measurePreserving Z hdiv t

def smoothPullback (Z : Field) (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (t : ℝ) : SmoothField →ₗ[ℝ] SmoothField :=
  SobolevPullbackOperator.smoothOperator (data Z hdiv t)

@[simp] theorem smoothPullback_apply (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (t : ℝ) (v : SmoothField) (x : Plane) :
    (smoothPullback Z hdiv t v : Plane → Plane) x = (v : Plane → Plane) (flow Z t x) := rfl

theorem smoothPullback_zero (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (v : SmoothField) :
    smoothPullback Z hdiv 0 v = v := by
  apply Subtype.ext
  funext x
  simp only [smoothPullback_apply, flow_zero]

theorem smoothPullback_add (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (s t : ℝ) (v : SmoothField) :
    smoothPullback Z hdiv (s + t) v =
      smoothPullback Z hdiv s (smoothPullback Z hdiv t v) := by
  apply Subtype.ext
  funext x
  simp only [smoothPullback_apply]
  rw [add_comm s t, flow_add]

def pullback (Z : Field) (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (m : ℕ) (t : ℝ) : Space m →L[ℝ] Space m :=
  SobolevPullbackOperator.operator (data Z hdiv t) m

@[simp] theorem pullback_ofSmooth (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (m : ℕ) (t : ℝ) (v : SmoothField) :
    pullback Z hdiv m t (ofSmooth m v) = ofSmooth m (smoothPullback Z hdiv t v) :=
  SobolevPullbackOperator.operator_ofSmooth _ _ _

theorem pullback_zero (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) :
    pullback Z hdiv m 0 = ContinuousLinearMap.id ℝ (Space m) :=
  SobolevPullbackOperator.operator_identity (data Z hdiv 0) m (fun _ => rfl) (flow_zero Z)

theorem pullback_add (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) (s t : ℝ) :
    pullback Z hdiv m (s + t) = (pullback Z hdiv m s).comp (pullback Z hdiv m t) := by
  apply DFunLike.coe_injective
  apply (ofSmooth_dense m).equalizer (pullback Z hdiv m (s + t)).continuous
    ((pullback Z hdiv m s).continuous.comp (pullback Z hdiv m t).continuous)
  funext v
  simp only [Function.comp_apply, pullback_ofSmooth,
    smoothPullback_add]

theorem pullback_neg_left (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) (t : ℝ) :
    (pullback Z hdiv m (-t)).comp (pullback Z hdiv m t) =
      ContinuousLinearMap.id ℝ (Space m) := by
  rw [← pullback_add, neg_add_cancel, pullback_zero]

theorem pullback_neg_right (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (m : ℕ) (t : ℝ) :
    (pullback Z hdiv m t).comp (pullback Z hdiv m (-t)) =
      ContinuousLinearMap.id ℝ (Space m) := by
  rw [← pullback_add, add_neg_cancel, pullback_zero]

/-- The inverse is actual pullback by the negative flow time. -/
def equivalence (Z : Field) (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (m : ℕ) (t : ℝ) : Space m ≃L[ℝ] Space m where
  toLinearEquiv :=
    { (pullback Z hdiv m t).toLinearMap with
      invFun := pullback Z hdiv m (-t)
      left_inv := fun v => DFunLike.congr_fun (pullback_neg_left Z hdiv m t) v
      right_inv := fun v => DFunLike.congr_fun (pullback_neg_right Z hdiv m t) v }
  continuous_toFun := (pullback Z hdiv m t).continuous
  continuous_invFun := (pullback Z hdiv m (-t)).continuous

@[simp] theorem equivalence_apply (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (m : ℕ) (t : ℝ) (v : Space m) :
    equivalence Z hdiv m t v = pullback Z hdiv m t v := rfl

theorem exists_compact_opNorm_bound (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (m : ℕ) (S : Set ℝ) (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ‖pullback Z hdiv m t‖ ≤ C :=
  SobolevPullbackOperator.exists_uniform_opNorm_bound (data Z hdiv)
    contDiff_const (PeriodicFlowJoint.flow_contDiff Z) S hS m

/-- Every input in the complete Sobolev space has a continuous time orbit. -/
theorem continuous_pullback (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (m : ℕ) (v : Space m) : Continuous (fun t => pullback Z hdiv m t v) :=
  SobolevPullbackOperator.continuous_apply (data Z hdiv)
    contDiff_const (PeriodicFlowJoint.flow_contDiff Z) m v

/-- Evaluation along an arbitrary continuous Sobolev curve is continuous.
Compact-time bounds suffice; no global bound for the flow is required. -/
theorem continuous_apply_curve (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0)
    (m : ℕ) (v : ℝ → Space m) (hv : Continuous v) :
    Continuous (fun t => pullback Z hdiv m t (v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C, _, hb⟩ := exists_compact_opNorm_bound Z hdiv m
    (Metric.closedBall t 1) (isCompact_closedBall t 1)
  have hc : Continuous (fun s : Metric.closedBall t 1 =>
      pullback Z hdiv m s.val (v s.val)) :=
    StrongLinearEvolution.continuous_apply
      (fun s : Metric.closedBall t 1 => pullback Z hdiv m s.val)
      (fun x => (continuous_pullback Z hdiv m x).comp continuous_subtype_val)
      C (fun s => hb s.val s.property) (fun s => v s.val)
      (hv.comp continuous_subtype_val)
  exact (continuousOn_iff_continuous_domRestrict.mpr hc).continuousAt
    (Metric.closedBall_mem_nhds t (by norm_num))

end FlowAnalysis.FlowSobolevGroup
