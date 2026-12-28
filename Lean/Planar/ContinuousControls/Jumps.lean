module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusCriterion.Closure
public import Planar.ContinuousControls.Model

/-! # Continuous controls for every smooth order-one shift -/

@[expose] public noncomputable section
namespace Planar.ContinuousControls
open Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open Families ForcedSpace ForcedEvolution
open PhysicalObservations (representativeField)
open Registry (period period_pos)
open ForcedReach (FreeEndpoint)

variable {ι : Type} [Fintype ι] {g : ι → SmoothField}

/-- Locally saturating families allow every smooth terminal shift at
order one, uniformly for compact parameter spaces. -/
theorem jumps (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (hs : LocallySaturating (spanFamily g))
    {ν T : ℝ} {f : ℝ → Registry.L2} (hν : 0 < ν) (hT : 0 < T)
    (hf : ∃ F, ForceCost.Approx 1 T f F) (he : FreeEndpoint 1 ν T f) :
    LastJump (fun i => representativeField (g i)) 1 ν T f he := by
  intro K _ _ _ b V
  let G := fun i => representativeField (g i)
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  let D := ConstructedSmoothEvolution.freeData _ hν'
  let Q := ForceCost.Q 1 f (ForcedStability.forceCost 1 (ν/period^2))
  let e := evolution K G 1 ν T f he
  have H : Model e hν' D Q := model he K le_rfl hν hT hf G D
  have ha : admissible (spanFamily g) (ambient e H.idle) := by
    refine ⟨Submodule.span_le.mpr ?_,isClosed_ambient _ _,periodic_euler_return hν' H⟩
    rintro _ ⟨i,rfl⟩
    exact index_mem he le_rfl hν hf H.idle i (hg i) (hz i) rfl
  have hle : generated (spanFamily g) ≤ ambient e H.idle :=
    sInf_le (s := {A | admissible (spanFamily g) A}) ha
  have h : strong 1 ≤ ambient e H.idle := (strong_le_generated (phase_span hg hz) hs).trans hle
  exact jump_relates e H.idle (ContinuousLinearMap.compLeftContinuous ℝ K (direction 1) V)
    (fun p => (V p).property.1) (fun p => h (V p).property) _

end Planar.ContinuousControls
