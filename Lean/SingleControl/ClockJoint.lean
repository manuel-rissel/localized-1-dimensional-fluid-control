module
public import SingleControl.ClockSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Smooth time families with jointly continuous derivatives -/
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

def SmoothFamily (A : K → ℝ → ℝ) : Prop :=
  (∀ k, ContDiff ℝ ∞ (A k)) ∧ ∀ j : ℕ,
    Continuous (fun u : K × ℝ => iteratedDeriv j (A u.1) u.2)

theorem SmoothFamily.eval (h : SmoothFamily A) :
    Continuous (fun u : K × ℝ => A u.1 u.2) := by simpa only [iteratedDeriv_zero] using h.2 0

theorem SmoothFamily.primitive_end (h : SmoothFamily A) (T : ℝ) :
    Continuous (fun k => primitive (A k) T) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := A)
    h.eval continuous_const

theorem SmoothFamily.mult (h : SmoothFamily A) (hf : ContDiff ℝ ∞ f) :
    SmoothFamily (fun k => A k * f) := by
  refine ⟨fun k => (h.1 k).mul hf,fun n => ?_⟩
  refine (continuous_finsetSum (Finset.range (n+1)) (fun i _ =>
    (continuous_const (y := (n.choose i : ℝ))).mul (h.2 i) |>.mul
      ((hf.continuous_iteratedDeriv (n-i) (by simp)).comp continuous_snd))).congr ?_
  intro u
  exact (iteratedDeriv_mul (n := n)
    ((h.1 u.1).of_le (by simp)).contDiffAt (hf.of_le (by simp)).contDiffAt).symm

theorem SmoothFamily.plus {D : K → ℝ → ℝ} (h : SmoothFamily A) (h' : SmoothFamily D) :
    SmoothFamily (A+D) := by
  refine ⟨fun k => (h.1 k).add (h'.1 k),fun n => ?_⟩
  apply ((h.2 n).add (h'.2 n)).congr
  intro u
  exact (iteratedDeriv_add (n := n)
    ((h.1 u.1).of_le (by simp)).contDiffAt ((h'.1 u.1).of_le (by simp)).contDiffAt).symm

end SingleControl.Clock
