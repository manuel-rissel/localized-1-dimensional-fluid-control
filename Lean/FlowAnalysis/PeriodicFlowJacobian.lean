module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicFlowJoint
public import FlowAnalysis.PhysicalStress

@[expose] public section

/-!
# The actual Jacobian of a divergence-free periodic flow

The determinant is differentiated in the two physical coordinates.  The
variational equation gives its logarithmic derivative as the actual
divergence along the trajectory.  Zero divergence therefore gives
determinant one, from which the change-of-variables theorem yields
preservation of planar Lebesgue measure.
-/

noncomputable section

namespace FlowAnalysis.PeriodicFlowJacobian

open Set MeasureTheory PeriodicForwardFlow PeriodicFlowVariational PeriodicFlowDerivative
open FlowAccessibility
open scoped ENNReal

abbrev Plane := ℝ × ℝ

theorem linearMap_apply_coordinates (A : Plane →L[ℝ] Plane) (v : Plane) :
    A v = v.1 • A (1, 0) + v.2 • A (0, 1) := by
  have he : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    ext <;> simp
  conv_lhs => rw [he]
  rw [map_add, map_smul, map_smul]

theorem determinant_trace_identity (A : Plane →L[ℝ] Plane) (u v : Plane) :
    planeDet (A u) v + planeDet u (A v) =
      ((A (1, 0)).1 + (A (0, 1)).2) * planeDet u v := by
  rw [linearMap_apply_coordinates A u, linearMap_apply_coordinates A v]
  simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem divergence_eq_trace (Z : Field) (x : Plane) :
    PhysicalStress.divergence Z.value x =
      (fderiv ℝ Z.value x (1, 0)).1 + (fderiv ℝ Z.value x (0, 1)).2 := by
  simp only [PhysicalStress.divergence, PhysicalStress.directional,
    fderiv.fst (Z.smooth.differentiable (by simp) x),
    fderiv.snd (Z.smooth.differentiable (by simp) x),
    ContinuousLinearMap.comp_apply]
  rfl

theorem hasDerivAt_planeDet (u v : ℝ → Plane) (u' v' : Plane) (t : ℝ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => planeDet (u s) (v s))
      (planeDet u' (v t) + planeDet (u t) v') t := by
  have hu1 : HasDerivAt (fun s => (u s).1) u'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2 : HasDerivAt (fun s => (u s).2) u'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv1 : HasDerivAt (fun s => (v s).1) v'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hv2 : HasDerivAt (fun s => (v s).2) v'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  convert (hu1.fun_mul hv2).fun_sub (hu2.fun_mul hv1) using 1 <;> dsimp [planeDet]
  ring

def jacobianDet (Z : Field) (t : ℝ) (x : Plane) : ℝ :=
  planeDet (variational Z t x (1, 0)) (variational Z t x (0, 1))

@[simp] theorem jacobianDet_zero (Z : Field) (x : Plane) : jacobianDet Z 0 x = 1 := by
  simp [jacobianDet, variational_zero, planeDet]

/-- Liouville's identity, with the actual divergence and the actual
constructed spatial derivative, follows from the checked 2×2 calculation. -/
theorem jacobianDet_hasDerivAt (Z : Field) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => jacobianDet Z s x)
      (PhysicalStress.divergence Z.value (flow Z t x) * jacobianDet Z t x) t := by
  have h := hasDerivAt_planeDet (fun s => variational Z s x (1, 0))
    (fun s => variational Z s x (0, 1)) _ _ t
    (variational_apply_hasDerivAt Z t x (1, 0)) (variational_apply_hasDerivAt Z t x (0, 1))
  rw [determinant_trace_identity, ← divergence_eq_trace] at h
  exact h

/-- The initial determinant is one and its genuine time derivative vanishes. -/
theorem jacobianDet_eq_one (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) (x : Plane) :
    jacobianDet Z t x = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun r => jacobianDet Z r x) 0 s := by
    simpa only [hdiv, zero_mul] using jacobianDet_hasDerivAt Z s x
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [jacobianDet_zero] using h

/-- The coordinate determinant is the basis-independent determinant used
by Mathlib's genuine change-of-variables theorem. -/
theorem linearMap_det_eq_planeDet (A : Plane →L[ℝ] Plane) :
    A.det = planeDet (A (1, 0)) (A (0, 1)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) A.toLinearMap, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, planeDet,
    ContinuousLinearMap.coe_coe]
  ring

theorem variational_det_eq_one (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) (x : Plane) :
    (variational Z t x : Plane →L[ℝ] Plane).det = 1 := by
  rw [linearMap_det_eq_planeDet]
  exact jacobianDet_eq_one Z hdiv t x

theorem fderiv_flow_det_eq_one (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) (x : Plane) :
    (fderiv ℝ (flow Z t) x).det = 1 := by
  rw [(flow_hasFDerivAt_space Z t x).fderiv]
  exact variational_det_eq_one Z hdiv t x

/-- Planar volume preservation is deduced from the actual derivative and
global bijectivity.  It is not supplied as a flow-data assumption. -/
theorem flow_measurePreserving (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) :
    MeasurePreserving (flow Z t) (volume : Measure Plane) volume := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Plane)
    (s := univ) (f := flow Z t) (f' := fun x => (variational Z t x : Plane →L[ℝ] Plane))
    MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (flow_hasFDerivAt_space Z t x).hasFDerivWithinAt)
    (flowHomeomorph Z t).injective.injOn
  have himage : flow Z t '' univ = (univ : Set Plane) := by
    rw [image_univ]
    exact (flowHomeomorph Z t).surjective.range_eq
  simp only [variational_det_eq_one Z hdiv, abs_one, ENNReal.ofReal_one,
    Measure.restrict_univ, himage] at h
  have hw : (volume : Measure Plane).withDensity (fun _ => (1 : ℝ≥0∞)) = volume := withDensity_one
  rw [hw] at h
  exact ⟨(flowHomeomorph Z t).continuous.measurable, h⟩

theorem flow_integral_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Z : Field) (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) (f : Plane → V) :
    (∫ x, f (flow Z t x)) = ∫ x, f x :=
  (flow_measurePreserving Z hdiv t).integral_comp (flowHomeomorph Z t).measurableEmbedding f

end FlowAnalysis.PeriodicFlowJacobian
