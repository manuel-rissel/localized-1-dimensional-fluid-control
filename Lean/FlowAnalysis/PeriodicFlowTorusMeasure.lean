module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicFlowJacobian
public import FlowAnalysis.PeriodicFlowTorus
public import FlowAnalysis.PeriodicSourceLift
public import FlowAnalysis.TorusIntegration
public import FlowAnalysis.SmoothFlowWords

@[expose] public section

/-!
# Actual Haar preservation of the descended divergence-free flow

A compact smooth partition weight has lattice periodization one.  Haar
integration of a continuous quotient function is its actual planar integral
against this weight.  Under a volume-preserving, lattice-equivariant flow,
the transported weight is compact and still has periodization one.  This
proves equality of all continuous test integrals, hence equality of the
actual finite Borel measures on the quotient torus.
-/

noncomputable section

namespace FlowAnalysis.PeriodicFlowTorusMeasure

open Set MeasureTheory Periodization LocalTorusForcing TorusFourier
open PeriodicForwardFlow PeriodicFlowTorus PeriodicSourceLift PeriodicFlowJacobian

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

/-- Any actual compact continuous partition weight computes the same
normalized Haar integral, through the proved unit-cell formula. -/
theorem integral_eq_weighted_plane (g : Torus → ℝ) (hg : Continuous g)
    (w : Plane → ℝ) (hw : Continuous w) (hc : HasCompactSupport w)
    (hp : ∀ x, periodize 1 w x = 1) :
    (∫ q : Torus, g q) = ∫ x : Plane, g (toTorus x) * w x := by
  rw [PeriodizationUnfolding.integral_periodic_mul_eq_cell
    (fun x => g (toTorus x)) w (hg.comp toTorus_continuous)
    (fun x n => by simp only [toTorus_shift]) hw hc 0 0]
  simp only [hp, mul_one]
  exact TorusIntegration.integral_eq_cell g hg 0 0

def transportedWeight (Z : Field) (t : ℝ) (x : Plane) : ℝ :=
  partitionWeight (flow Z (-t) x)

theorem transportedWeight_continuous (Z : Field) (t : ℝ) :
    Continuous (transportedWeight Z t) :=
  partitionWeight_contDiff.continuous.comp (flowHomeomorph Z (-t)).continuous

theorem transportedWeight_hasCompactSupport (Z : Field) (t : ℝ) :
    HasCompactSupport (transportedWeight Z t) :=
  partitionWeight_hasCompactSupport.comp_homeomorph (flowHomeomorph Z (-t))

/-- Lattice equivariance preserves the exact partition identity.  No
Jacobian or integral argument is needed for this identity of finite sums. -/
theorem periodize_transportedWeight (Z : Field) (t : ℝ) (x : Plane) :
    periodize 1 (transportedWeight Z t) x = 1 := by
  change (∑ᶠ n : Lattice, partitionWeight (flow Z (-t) (x + shift 1 n))) = 1
  simp_rw [flow_shift]
  exact periodize_partitionWeight (flow Z (-t) x)

/-- Planar change of variables plus the transported partition weight gives
invariance of every actual continuous real test integral on the torus. -/
theorem torusFlow_integral_comp_continuous (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ)
    (g : Torus → ℝ) (hg : Continuous g) :
    (∫ q : Torus, g (torusFlow Z t q)) = ∫ q : Torus, g q := by
  have hcomp : Continuous (fun q => g (torusFlow Z t q)) :=
    hg.comp (torusFlowHomeomorph Z t).continuous
  calc
    (∫ q : Torus, g (torusFlow Z t q)) =
        ∫ x : Plane, g (toTorus (flow Z t x)) * partitionWeight x := by
      rw [integral_eq_weighted_plane _ hcomp partitionWeight partitionWeight_contDiff.continuous
        partitionWeight_hasCompactSupport periodize_partitionWeight]
      simp only [torusFlow_toTorus]
    _ = ∫ x : Plane, g (toTorus x) * transportedWeight Z t x := by
      simpa only [transportedWeight, flow_neg_left] using
        flow_integral_comp Z hdiv t (fun x => g (toTorus x) * transportedWeight Z t x)
    _ = ∫ q : Torus, g q :=
      (integral_eq_weighted_plane g hg (transportedWeight Z t)
        (transportedWeight_continuous Z t) (transportedWeight_hasCompactSupport Z t)
        (periodize_transportedWeight Z t)).symm

/-- The actual quotient Haar measure, rather than a newly defined invariant
measure, is preserved by the descended flow. -/
theorem torusFlow_measurePreserving (Z : Field)
    (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) :
    MeasurePreserving (torusFlow Z t) (volume : Measure Torus) volume := by
  refine ⟨(torusFlowHomeomorph Z t).continuous.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  change (∫ x : Torus, g x ∂Measure.map (torusFlowHomeomorph Z t) volume) = _
  rw [(torusFlowHomeomorph Z t).measurableEmbedding.integral_map]
  exact torusFlow_integral_comp_continuous Z hdiv t g g.continuous

/-- Once measure equality is proved, the actual Bochner change-of-variables
identity holds for arbitrary target normed spaces and arbitrary integrands. -/
theorem torusFlow_integral_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Z : Field) (hdiv : ∀ x, PhysicalStress.divergence Z.value x = 0) (t : ℝ) (g : Torus → V) :
    (∫ q : Torus, g (torusFlow Z t q)) = ∫ q : Torus, g q :=
  (torusFlow_measurePreserving Z hdiv t).integral_comp (torusFlowHomeomorph Z t).measurableEmbedding g

/-- The actual projected localized sources already have zero divergence,
so their complete quotient flows preserve Haar without an extra premise. -/
theorem projected_torusFlow_measurePreserving {ω : Set Torus}
    (s : LocalizedProjectedSpanning.Source ω) (t : ℝ) :
    MeasurePreserving (torusFlow (projectedField s) t) (volume : Measure Torus) volume :=
  torusFlow_measurePreserving (projectedField s)
    (LocalizedProjectedSpanning.velocity_divergence s) t

/-- Every time slice of an actual clocked finite composition preserves the
given measure once the individual complete flows do. -/
theorem scheduled_measurePreserving {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (F : I → ℝ → X ≃ₜ X)
    (hF : ∀ i t, MeasurePreserving (F i t) μ μ)
    (w : List (SmoothFlowWords.Letter I)) (k t : ℝ) :
    MeasurePreserving (SmoothFlowWords.scheduledHomeomorph F w k t) μ μ := by
  induction w generalizing k with
  | nil => exact MeasurePreserving.id μ
  | cons a w ih => exact (ih (k + 1)).comp (hF a.1.1 (SmoothFlowWords.letterClock a k t))

/-- The concrete smooth visiting/return schedule constructed from projected
localized sources has genuine Haar-preserving time slices. -/
theorem projected_unitTrajectory_measurePreserving {ω : Set Torus}
    (w : List (SmoothFlowWords.Letter (LocalizedProjectedSpanning.Source ω))) (t : ℝ) :
    MeasurePreserving
      (SmoothFlowWords.unitTrajectory
        (fun s r => torusFlowHomeomorph (projectedField s) r) w t)
      (volume : Measure Torus) volume :=
  scheduled_measurePreserving volume (fun s r => torusFlowHomeomorph (projectedField s) r)
    projected_torusFlow_measurePreserving w 0 (SmoothFlowWords.duration w * t)

end FlowAnalysis.PeriodicFlowTorusMeasure
