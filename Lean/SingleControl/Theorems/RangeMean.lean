module
public import SingleControl.Theorems.RangeCore
public import SingleControl.Theorems.FourierCriterion
public import Planar.Approximation.TorusTargets

/-! # Projection onto the physical mean-zero Sobolev velocities -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RangeReduction

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget variations)
open Planar.Periodic (V smoothVelocity smooth_underlying)
open Planar.FourierInteraction (phases cosine_divergence)
open Planar.FourierControl (zero_mean)
open AutonomousVorticityEvolution (constantField)
open SingleControl.Periodic (mem_variations_iff)
attribute [local irreducible] TorusSobolev.HasOrder

variable {r : ℕ}

/-- The unit-cell velocity has a reciprocal period factor, which cancels
when the field is returned to the physical torus. -/
def constantVelocity (r : ℕ) : Plane →L[ℝ] V r :=
  ((PeriodRealSobolev.rescale period_pos (r : ℝ)).comp
    ((PhysicalMeanZeroDensity.constantRealization r).comp
      (period⁻¹ • ContinuousLinearMap.id ℝ Plane))).codRestrict _ (fun p =>
    (smoothVelocity r (constantField (period⁻¹ • p))
      (AutonomousVorticityInvariants.constantField_divergence _)).property)

theorem constant_value (r : ℕ) (p : Plane) :
    forget r (constantVelocity r p).val = toL2 (Momentum.constantField p) :=
  Planar.Approximation.Periodic.constant_value r p

def spatialMean (r : ℕ) : V r →L[ℝ] Plane :=
  let m := ForcedMean.meanCLM.comp ((forget r).comp (V r).subtypeL)
  let row (i : Fin 2) := Complex.reCLM.comp ((ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℝ] ℂ).comp m)
  (row 0).prod (row 1)

theorem spatialMean_value (v : V r) :
    spatialMean r v = ((mean (forget r v.val) 0).re, (mean (forget r v.val) 1).re) := by
  rw [← ForcedMean.meanCLM_apply]
  rfl

theorem mean_constant (v : V r) :
    mean (forget r (constantVelocity r (spatialMean r v)).val) = mean (forget r v.val) := by
  rw [constant_value, spatialMean_value]
  funext i
  rw [Momentum.mean_toL2]
  simp only [Momentum.constantField_apply, integral_const, probReal_univ, one_smul]
  have hv : Velocity (forget r v.val) := v.property
  fin_cases i <;> exact ForcedMean.real_mean hv.1 _

/-- Subtract the constant field equal to the true spatial mean. -/
def removeMean (r : ℕ) : V r →L[ℝ] V r :=
  ContinuousLinearMap.id ℝ (V r) - (constantVelocity r).comp (spatialMean r)

theorem removeMean_apply (v : V r) :
    removeMean r v = v - constantVelocity r (spatialMean r v) := rfl

theorem removeMean_physical (v : V r) :
    forget r (removeMean r v).val = forget r v.val - toL2 (Momentum.constantField
      ((mean (forget r v.val) 0).re,(mean (forget r v.val) 1).re)) := by
  rw [removeMean_apply, Submodule.coe_sub, map_sub, constant_value, spatialMean_value]

theorem removeMean_zero (v : V r) : mean (forget r (removeMean r v).val) = 0 := by
  rw [removeMean_apply, Submodule.coe_sub, map_sub, ← ForcedMean.meanCLM_apply, map_sub,
    ForcedMean.meanCLM_apply, ForcedMean.meanCLM_apply, mean_constant, sub_self]

theorem fixed_iff (v : V r) : removeMean r v = v ↔ mean (forget r v.val) = 0 := by
  refine ⟨fun h => h ▸ removeMean_zero v, fun h => ?_⟩
  have h0 : spatialMean r v = 0 := by simp [spatialMean_value,h]
  rw [removeMean_apply, h0, map_zero, sub_zero]

theorem fixed_sub_iff (u v : V r) :
    removeMean r (u-v) = u-v ↔ mean (forget r u.val) = mean (forget r v.val) := by
  rw [fixed_iff, Submodule.coe_sub, map_sub, ← ForcedMean.meanCLM_apply,
    map_sub, ForcedMean.meanCLM_apply, ForcedMean.meanCLM_apply, sub_eq_zero]

theorem idempotent (v : V r) : removeMean r (removeMean r v) = removeMean r v :=
  (fixed_iff _).mpr (removeMean_zero v)

theorem mem_range_iff (v : V r) :
    v ∈ LinearMap.range (removeMean r).toLinearMap ↔ v.val ∈ variations r := by
  rw [mem_variations_iff]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨(removeMean r w).property,removeMean_zero w⟩
  · exact fun h => ⟨v,(fixed_iff v).mpr h.2⟩

/-- A concrete smooth variation in every physical Sobolev order, even r=0. -/
theorem variation_ne_zero (r : ℕ) : ∃ w : V r, removeMean r w = w ∧ w ≠ 0 := by
  let v := phases.cosine (1,0)
  let w := smoothVelocity r v (cosine_divergence (1,0))
  have he : forget r w.val = PhysicalObservations.physical v := smooth_underlying r v _
  refine ⟨w,(fixed_iff w).mpr ?_,?_⟩
  · have h := Planar.FiniteControls.mean_representative (zero_mean (1,0)).1
    rw [PhysicalObservations.toL2_representativeField] at h
    exact (congrArg mean he).trans h
  · intro h
    have hv : v ≠ 0 := cosine_ne (by decide : ((1,0) : ℤ × ℤ) ≠ 0)
    apply physical_ne_zero hv
    rw [← he, h, Submodule.coe_zero, map_zero]

end SingleControl.Theorems.RangeReduction
