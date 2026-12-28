module
public import SingleControl.OutletExampleFirst
public import SingleControl.InvisibleNonlinear

/-! # The disk example

Only the outlet is moved. Both observed endpoint maps have zero
derivative at rest. In the second configuration arbitrarily small
pulses give nonzero observations and full steering is possible.
-/

@[expose] public noncomputable section
namespace SingleControl.OutletExample
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reflection SingleControl.Invisible
open scoped Topology InnerProductSpace ContDiff Real

open EndpointRank
variable {ν a T : ℝ}

theorem moved_control : LocalSaturation Chart.disk_domain shifted spin ∧
    Steering shifted spin ∧ FromRest Chart.disk_domain shifted spin := by
  obtain ⟨hs,ht,hr⟩ := reflection_criterion Chart.disk_domain moved_trace overlap
  exact ⟨hs.mp no_moved_mirror,ht.mp no_moved_mirror,hr.mp no_moved_mirror⟩

theorem outlets (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    Silent Chart.disk_domain original spin ν a T ∧ Silent Chart.disk_domain shifted spin ν a T ∧
      (∀ u : space a T true, ¬Detects Chart.disk_domain original spin ν u) ∧
      GenericDetection Chart.disk_domain shifted spin ν a T := by
  obtain ⟨h₁,h₂⟩ := both_silent hν ha hat
  exact ⟨h₁,h₂,left_undetectable hν ha hat,
    (nonlinear_detection Chart.disk_domain moved_trace overlap no_moved_mirror hν ha hat).2⟩

end SingleControl.OutletExample
