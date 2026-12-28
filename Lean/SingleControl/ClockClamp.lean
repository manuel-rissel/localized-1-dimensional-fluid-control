module
public import SingleControl.ClockCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Constant primitives outside the control interval -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}

theorem clamped (hf : Control T T f) (hT : 0 ≤ T) (t : ℝ) :
    primitive f t = primitive f (max 0 (min t T)) := by
  have he := hf.support
  rw [sub_self] at he
  have hoff (t : ℝ) (ht : t ∉ Ioo 0 T) : f t = 0 :=
    Function.notMem_support.mp (fun h => ht (he (subset_tsupport _ h)))
  rcases le_total t 0 with ht|ht
  · rw [min_eq_left (ht.trans hT),max_eq_left ht]
    exact (Cone.Transition.primitive_flat hf.smooth.continuous ht (fun x hx =>
      hoff x (fun h => hx.2.not_gt h.1))).symm
  rcases le_total t T with h|h
  · rw [min_eq_left h,max_eq_right ht]
  rw [min_eq_right h,max_eq_right hT]
  exact Cone.Transition.primitive_flat hf.smooth.continuous h
    (fun x hx => hoff x (fun h => hx.1.not_gt h.2))

end SingleControl.Clock
