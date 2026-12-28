module
public import SingleControl.ClockRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Length of the modified region and a derivative bound -/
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

theorem box_volume (ρ e : ℝ) : volume.real (box ρ e) = 4*ρ^2 := by
  rw [box,Real.volume_real_Icc,max_eq_left (by linarith [sq_nonneg ρ])]
  ring

theorem change_measure (ρ : ℝ) (σ : Fin n → Pulse.Slot) :
    volume.real (changeSet ρ σ) ≤ n*(4*ρ^2) := by
  refine (measureReal_iUnion_fintype_le (μ := volume) (fun i => box ρ (σ i).stop)).trans_eq ?_
  simp only [box_volume,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem derivative_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv bump x| ≤ B := by
  have h : ContDiff ℝ ∞ (⇑bump) := bump.contDiff
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2:ℝ) 2)
    (h.continuous_deriv (by simp)).continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-2:ℝ) 2
  · rw [← Real.norm_eq_abs]
    exact (hB x hx).trans (le_max_left _ _)
  have hx' : x ∉ tsupport (⇑bump) := by
    rw [bump.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact fun he => hx (abs_le.mp he)
  rw [Function.notMem_support.mp (show x ∉ Function.support (deriv (⇑bump)) from
    fun h' => hx' (tsupport_deriv_subset (subset_tsupport _ h'))),abs_zero]
  exact le_max_right _ _

end SingleControl.Clock
