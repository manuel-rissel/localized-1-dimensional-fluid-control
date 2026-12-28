module
public import SingleControl.ClockTiming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Cell centers and the preceding sampling gaps -/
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

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.cell (i : Fin n) :
    (σ i).stop ∈ Ioc (a+h*i.val) (a+h*i.val+h) := by
  rw [m.center]
  exact ⟨by linarith [m.step],by linarith [m.step]⟩

theorem Timing.span (i : Fin n) :
    a+h/2 ≤ (σ i).stop ∧ (σ i).stop+h/2 ≤ b := by
  have hh : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  rw [m.center]
  constructor
  · linarith [mul_nonneg m.step.le (Nat.cast_nonneg (α := ℝ) i.val)]
  linarith [mul_le_mul_of_nonneg_left hh m.step.le,m.width]

theorem Timing.spacing (hij : i < j) : (σ i).stop+h ≤ (σ j).stop := by
  have hh : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  rw [m.center,m.center]
  linarith [mul_le_mul_of_nonneg_left hh m.step.le]

theorem Timing.mono : StrictMono (ends σ) :=
  fun _ _ hij => (lt_add_of_pos_right _ m.step).trans_le (m.spacing hij)

theorem Timing.inside (i : Fin n) : ends σ i ∈ Ioo 0 T := by
  have hi := m.span i
  unfold ends
  exact ⟨by linarith [m.start,m.step],by linarith [m.finish,m.step]⟩

theorem Timing.gap (i : Fin n) : a < origin (σ i) ((1/4)*h) := by
  rw [origin,m.radius]
  linarith [m.small,(m.span i).1,sq_nonneg ρ]

end SingleControl.Clock
