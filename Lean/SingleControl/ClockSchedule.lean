module
public import SingleControl.ClockSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # A separated schedule with an initial free interval -/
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

theorem Timing.before (hij : i < j) : (σ i).stop+1/4*h ≤ begins σ j := by
  rw [begins,m.radius]
  linarith [m.spacing hij,m.small,m.step,sq_nonneg ρ]

theorem Timing.history : History.Started Finset.univ (begins σ) (ends σ) (1/4) h T := by
  have hi (i) : begins σ i ≤ ends σ i := sub_le_self _ (sq_nonneg _)
  refine ⟨by norm_num,m.step,fun i _ => (m.start.trans (m.gap i)).le,
    fun i _ => (hi i).trans (m.inside i).2.le,fun i _ => hi i,?_⟩
  intro i _ j _ hj
  exact (lt_or_gt_of_ne hj).imp (fun h => m.before h) (fun h => m.before h)

theorem Timing.packed : Packed T T σ := by
  have hz (i) : 0 ≤ begins σ i :=
    (m.start.trans (m.gap i)).le.trans (sub_le_self _ (by linarith [m.step]))
  refine ⟨hz,?_,?_⟩
  · intro i t ht
    rw [sub_self]
    exact ⟨(hz i).trans_lt ht.1,ht.2.trans (m.inside i).2⟩
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro t ht ht'
  rcases lt_or_gt_of_ne hij with hi|hi
  · exact ht'.1.not_ge ((ht.2.trans_le (le_add_of_nonneg_right
      (show 0 ≤ 1/4*h by linarith [m.step]))).le.trans (m.before hi))
  exact ht.1.not_ge ((ht'.2.trans_le (le_add_of_nonneg_right
    (show 0 ≤ 1/4*h by linarith [m.step]))).le.trans (m.before hi))

end SingleControl.Clock
