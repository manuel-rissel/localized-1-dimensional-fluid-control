module
public import SingleControl.ClockMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Uniform variation under temporal rescaling -/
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

variable {B : ℝ}
theorem cut_derivative (hr : 0 < ρ) (hB : ∀ x, |deriv bump x| ≤ B) (x t : ℝ) :
    |deriv (cut ρ x) t| ≤ B/ρ^2 := by
  have h : ContDiff ℝ ∞ (⇑bump) := bump.contDiff
  have hd := ((h.differentiable (by simp) _).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const x).div_const (ρ^2))).deriv
  change |deriv ((⇑bump) ∘ fun t => (t-x)/ρ^2) t| ≤ _
  rw [hd,mul_one_div,abs_div,abs_of_pos (pow_pos hr 2)]
  exact div_le_div_of_nonneg_right (hB _) (sq_nonneg _)

theorem cut_variation (hr : 0 < ρ) (hB : ∀ x, |deriv bump x| ≤ B) (x : ℝ) :
    (∫ t in box ρ x, |deriv (cut ρ x) t|) ≤ 4*B := by
  have hi : IntegrableOn (fun t => |deriv (cut ρ x) t|) (box ρ x) := ((cut_smooth ρ x).continuous_deriv (by simp)).abs.integrableOn_Icc
    (a := x-2*ρ^2) (b := x+2*ρ^2)
  have hj : IntegrableOn (fun _ => B/ρ^2) (box ρ x) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (setIntegral_mono_on hi hj measurableSet_Icc (fun t _ => cut_derivative hr hB x t)).trans_eq ?_
  rw [setIntegral_const,box_volume,smul_eq_mul]
  field_simp

end SingleControl.Clock
