module
public import SingleControl.ClockDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Derivative of the mask over a preceding gap -/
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

def strip (h : ℝ) (σ : Fin n → Pulse.Slot) (i : Fin n) :=
  Icc (origin (σ i) (1/4*h)) (σ i).stop

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.strip_sub (i : Fin n) : strip h σ i ⊆ Icc 0 T :=
  Icc_subset_Icc (m.start.trans (m.gap i)).le (m.inside i).2.le

theorem Timing.derivative (i : Fin n) (ht : t ∈ strip h σ i) :
    |deriv (mask ρ σ) t| = |deriv (cut ρ (σ i).stop) t| := by
  have he : t ∈ Icc ((σ i).stop-h/2) ((σ i).stop+h/2) := by
    have hh := ht.1
    rw [origin,m.radius] at hh
    exact ⟨by linarith [m.small,sq_nonneg ρ],by linarith [ht.2,m.step]⟩
  have hd := (((cut_smooth ρ (σ i).stop).differentiable (by simp) t).hasDerivAt.const_sub 1).deriv
  rw [(m.single_mask he).deriv_eq,hd,abs_neg]

end SingleControl.Clock
