module
public import SingleControl.MeshVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Absolute cost of a signed pulse over its sampling interval -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time)
variable {Ω Γ : Set Plane} {s : Slot} {T g A B C X : ℝ}
  {dom : Domain Ω Γ} {z : Scalar Ω} {V : H Ω} {a b : ℝ → ℝ}

def totalToll (dom : Domain Ω Γ) (z : Scalar Ω) (V : H Ω) (A B C T X : ℝ) :=
  chargeBudget dom z V A B C T X + X*‖z‖

theorem in_slot (hs : Function.support b ⊆ s.window) :
    (fun r => ‖b r‖) = (Flux.times s.stop s.r).indicator (fun r => ‖b r‖) := by
  ext r
  by_cases ht : r ∈ Flux.times s.stop s.r
  · exact (indicator_of_mem ht (fun r => ‖b r‖)).symm
  rw [indicator_of_notMem ht,Function.notMem_support.mp
    (fun h => ht (Ioo_subset_Icc_self (hs h))),norm_zero]

theorem pulse_budget (hg : 0 ≤ g) (hb : Function.support b ⊆ s.window) :
    (∫ r in Icc 0 (span s g), ‖b (shift s g r)‖) =
    ∫ t in Flux.times s.stop s.r, ‖b t‖ := by
  have hi : Flux.times s.stop s.r ⊆ Icc (origin s g) s.stop :=
    Icc_subset_Icc_left (sub_le_self _ hg)
  rw [show (fun r => ‖b (shift s g r)‖) = (fun r => (fun t => ‖b t‖) (origin s g+r)) from rfl,
    Slice.shifted hg (fun t => ‖b t‖)]
  exact (congrArg (fun f : ℝ → ℝ => ∫ t in Icc (origin s g) s.stop, f t)
    (in_slot hb)).trans (by rw [setIntegral_indicator (t := Flux.times s.stop s.r) measurableSet_Icc,
      inter_eq_self_of_subset_right hi])

end SingleControl.Mesh.Energy
