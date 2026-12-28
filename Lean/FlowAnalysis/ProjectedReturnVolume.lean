module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ProjectedReturnTrajectory
public import FlowAnalysis.PeriodicFlowTorusMeasure

@[expose] public section

/-!
# Actual volume preservation of the constructed return schedule

Every letter of the clocked word is the complete flow of an actual
divergence-free projected localized source.  Consequently all scheduled
time slices, on both the plane and the quotient torus, preserve their
actual volume measures.  Their inverses preserve the same measures.

The quotient homeomorphism and its inverse are identified with the
already constructed smooth planar lifts; no volume-preservation premise
is imposed on the return trajectory.
-/

noncomputable section

namespace FlowAnalysis.ProjectedReturnVolume

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier
open PeriodicForwardFlow PeriodicFlowTorus ProjectedReturnTrajectory SmoothFlowWords

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ω : Set Torus}

/-- The actual quotient homeomorphism underlying the visiting schedule. -/
def quotientHomeomorph (w : Word (ω := ω)) (t : ℝ) : Torus ≃ₜ Torus :=
  scheduledHomeomorph ProjectedFlowAccessibility.family w 0 (duration w * t)

theorem quotientHomeomorph_eq_unitTrajectory (w : Word (ω := ω)) (t : ℝ) :
    (quotientHomeomorph w t : Torus → Torus) =
      unitTrajectory ProjectedFlowAccessibility.family w t := rfl

/-- The smooth planar time slice is literally a lift of this quotient map. -/
theorem quotientHomeomorph_toTorus (w : Word (ω := ω)) (t : ℝ) (p : Plane) :
    quotientHomeomorph w t (toTorus p) = toTorus (trajectoryHomeomorph w t p) :=
  (trajectory_toTorus w t p).symm

/-- The inverse quotient map has the actual inverse planar time slice as lift. -/
theorem quotientHomeomorph_inverse_toTorus (w : Word (ω := ω)) (t : ℝ) (p : Plane) :
    (quotientHomeomorph w t).symm (toTorus p) =
      toTorus ((trajectoryHomeomorph w t).symm p) := by
  apply (quotientHomeomorph w t).injective
  rw [(quotientHomeomorph w t).apply_symm_apply, quotientHomeomorph_toTorus,
    (trajectoryHomeomorph w t).apply_symm_apply]

/-- Lattice equivariance also holds for the actual smooth inverse. -/
theorem trajectory_inverse_shift (w : Word (ω := ω)) (t : ℝ) (p : Plane) (n : Lattice) :
    (trajectoryHomeomorph w t).symm (p + shift 1 n) =
      (trajectoryHomeomorph w t).symm p + shift 1 n := by
  apply (trajectoryHomeomorph w t).injective
  rw [(trajectoryHomeomorph w t).apply_symm_apply]
  change p + shift 1 n = trajectory w t ((trajectoryHomeomorph w t).symm p + shift 1 n)
  rw [trajectory_shift]
  exact congrArg (fun x => x + shift 1 n) ((trajectoryHomeomorph w t).apply_symm_apply p).symm

/-- Every actual planar scheduled time slice preserves Lebesgue measure. -/
theorem trajectory_measurePreserving (w : Word (ω := ω)) (t : ℝ) :
    MeasurePreserving (trajectoryHomeomorph w t) (volume : Measure Plane) volume :=
  PeriodicFlowTorusMeasure.scheduled_measurePreserving volume planarFamily
    (fun s r => PeriodicFlowJacobian.flow_measurePreserving (projectedField s)
      (LocalizedProjectedSpanning.velocity_divergence s) r) w 0 (duration w * t)

theorem trajectory_inverse_measurePreserving (w : Word (ω := ω)) (t : ℝ) :
    MeasurePreserving (trajectoryHomeomorph w t).symm (volume : Measure Plane) volume :=
  MeasurePreserving.symm (trajectoryHomeomorph w t).toMeasurableEquiv
    (trajectory_measurePreserving w t)

/-- Every actual quotient scheduled time slice preserves normalized Haar measure. -/
theorem quotientHomeomorph_measurePreserving (w : Word (ω := ω)) (t : ℝ) :
    MeasurePreserving (quotientHomeomorph w t) (volume : Measure Torus) volume :=
  PeriodicFlowTorusMeasure.projected_unitTrajectory_measurePreserving w t

theorem quotientHomeomorph_inverse_measurePreserving (w : Word (ω := ω)) (t : ℝ) :
    MeasurePreserving (quotientHomeomorph w t).symm (volume : Measure Torus) volume :=
  MeasurePreserving.symm (quotientHomeomorph w t).toMeasurableEquiv
    (quotientHomeomorph_measurePreserving w t)

/-- Inverse pullback has the genuine Haar change-of-variables identity. -/
theorem quotientHomeomorph_inverse_integral_comp {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : Word (ω := ω)) (t : ℝ) (g : Torus → V) :
    (∫ q : Torus, g ((quotientHomeomorph w t).symm q)) = ∫ q : Torus, g q :=
  (quotientHomeomorph_inverse_measurePreserving w t).integral_comp
    (quotientHomeomorph w t).symm.measurableEmbedding g

end FlowAnalysis.ProjectedReturnVolume
