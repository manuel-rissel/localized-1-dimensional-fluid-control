module
public import SingleControl.MeshEnergyLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # An actual two-lift trajectory supplies the local energy data -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time shift_ae)
open SingleControl.Calibration (signedDrift)
variable {Ω Γ : Set Plane} {s : Pulse.Slot} {g v T A B C R X : ℝ}
  {dom : Domain Ω Γ} {z ψ z₁ : Scalar Ω} {V H₀ D₀ D₁ : H Ω}
  {a b c : ℝ → ℝ} {W Q Z : ℝ → Scalar Ω} {P G L F : ℝ → H Ω}

theorem of_motion {α : ℝ → ℝ} {x : Scalar Ω}
    (hq : TwoLift.Motion dom V (s.stop-v) x (fun t => F (v+t))
      (fun t => α (v+t)) (fun t => a (v+t)) (fun t => c (v+t))
      z z₁ D₀ D₁ W G P)
    (hg : 0 ≤ g) (hv : v ≤ origin s g) (he : ∀ t ∈ Icc v s.stop, α t = a t+b t) :
    Local dom s g V a b c z z₁ D₀ D₁ (fun t => W (t-v)) F
      (fun t => G (t-v)) (fun t => P (t-v)) := by
  have h₁ := sub_nonneg.mpr hv
  have h₂ : origin s g-v + span s g ≤ s.stop-v := by
    unfold origin span
    linarith
  have h₃ (r : ℝ) : origin s g-v+r = shift s g r-v := by unfold SlotEnergy.shift; ring
  have hd : 0 ≤ span s g := add_nonneg hg (sq_nonneg _)
  have hj (r : ℝ) : v+(shift s g r-v) = shift s g r := add_sub_cancel _ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply hq.continuous.comp (continuous_id.sub continuous_const).continuousOn
    exact fun _ ht => ⟨sub_nonneg.mpr (hv.trans ht.1),sub_le_sub_right ht.2 v⟩
  · simpa only [Function.comp_def,h₃] using free_square h₁ h₂ hq.diff
  · filter_upwards [shift_ae h₁ h₂ hq.graph] with r hr
    simpa only [h₃,hj] using hr
  · filter_upwards [shift_ae h₁ h₂ hq.advects,ae_restrict_mem measurableSet_Icc] with r hr ht
    have h := he _ (Icc_subset_Icc_left hv (shift_into s g ht))
    apply flux_split _ h
    simpa only [h₃,hj] using hr
  · simpa only [Function.comp_def,h₃,hj] using free_square h₁ h₂ hq.square
  · simpa only [Function.comp_def,h₃,hj] using free_shift h₁ hd h₂ hq.equation hq.square

end SingleControl.Mesh.Energy
