module
public import SingleControl.ClockStrip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Uniform integral of the mask derivative on each gap -/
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

theorem Timing.mask_variation {B : ℝ} (hB : ∀ x, |deriv bump x| ≤ B) (i : Fin n) :
    (∫ t in strip h σ i, |deriv (mask ρ σ) t|) ≤ 4*B := by
  let e := (σ i).stop
  let F := fun t => |deriv (cut ρ e) t|
  have hi : IntegrableOn F (box ρ e) := ((cut_smooth ρ e).continuous_deriv (by simp)).abs.integrableOn_Icc
  have he : (box ρ e).indicator F = F := by
    ext t
    by_cases ht : t ∈ box ρ e
    · exact indicator_of_mem ht _
    rw [indicator_of_notMem ht]
    have hz : t ∉ Function.support (deriv (cut ρ e)) :=
      fun hj => ht (cut_support (m.positive i) _ (tsupport_deriv_subset (subset_tsupport _ hj)))
    exact (congrArg abs (Function.notMem_support.mp hz)).trans abs_zero |>.symm
  have hh : (∫ t in strip h σ i, |deriv (mask ρ σ) t|) =
      ∫ t in strip h σ i, (box ρ e).indicator F t := by
    rw [he]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => m.derivative i ht
  rw [hh,setIntegral_indicator (t := box ρ e) measurableSet_Icc]
  exact (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ h => h.2)).trans
      (cut_variation (m.positive i) hB e)

end SingleControl.Clock
