module
public import SingleControl.ClockMasked
public import SingleControl.ClockFamilies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Compensating the scalar integral before the first cell -/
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

open SingleControl.Cone.Transition

def refund (a : ℝ) := ramp (a/4) (a/4) 1

theorem refund_smooth (a : ℝ) : ContDiff ℝ ∞ (refund a) := ramp_smooth _ _ _

theorem refund_support (ha : 0 < a) : tsupport (refund a) ⊆ Icc (a/4) (a/2) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hp : 0 < a/4 := by positivity
  exact ⟨le_of_not_gt fun h => ht (ramp_before hp h.le),
    le_of_not_gt fun h => ht (ramp_after hp (by linarith))⟩

theorem refund_end (ha : 0 < a) (hat : a ≤ t) : primitive (refund a) t = 1 :=
  ramp_end (by positivity) (by positivity) (by linarith) _

theorem refund_le (ha : 0 < a) (t : ℝ) : |primitive (refund a) t| ≤ 1 := by
  rw [refund,ramp_primitive (by positivity) (by positivity),one_mul]
  exact (abs_of_nonneg (P_range _).1).trans_le (P_range _).2

theorem refund_null (ha : 0 < a) (ht : a ≤ t) : refund a =ᶠ[𝓝 t] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => by linarith [(refund_support ha h).2]

def adjusted (ρ : ℝ) (σ : Fin n → Pulse.Slot) (a d : ℝ) (f : ℝ → ℝ) :=
  f * mask ρ σ + d • refund a

def loss (ρ T : ℝ) (σ : Fin n → Pulse.Slot) (f : ℝ → ℝ) :=
  primitive f T - primitive (f * mask ρ σ) T

end SingleControl.Clock
