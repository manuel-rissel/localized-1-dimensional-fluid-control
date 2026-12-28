module
public import SingleControl.ClockIsolated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Support and range of the clock mask -/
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

def changeSet (ρ : ℝ) (σ : Fin n → Pulse.Slot) := ⋃ i, box ρ (σ i).stop

theorem changeSet_meas (ρ : ℝ) (σ : Fin n → Pulse.Slot) :
    MeasurableSet (changeSet ρ σ) := MeasurableSet.iUnion fun _i => measurableSet_Icc

variable (m : Timing T a b h ρ σ)
include m

theorem Timing.unmodified (ht : t ∉ changeSet ρ σ) : mask ρ σ t = 1 := by
  rw [mask,Finset.sum_eq_zero,sub_zero]
  intro j _
  by_contra h
  exact ht (mem_iUnion.mpr ⟨j,cut_support (m.positive j) _ (subset_tsupport _ h)⟩)

theorem Timing.mask_range (t : ℝ) : mask ρ σ t ∈ Icc (0:ℝ) 1 := by
  by_cases ht : t ∈ changeSet ρ σ
  · obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    have he : t ∈ Icc ((σ i).stop-h/2) ((σ i).stop+h/2) :=
      ⟨by linarith [hi.1,m.small,sq_nonneg ρ],by linarith [hi.2,m.small,sq_nonneg ρ]⟩
    rw [(m.single_mask he).eq_of_nhds]
    have hm := cut_range ρ (σ i).stop t
    exact ⟨sub_nonneg.mpr hm.2,sub_le_self _ hm.1⟩
  rw [m.unmodified ht]
  exact ⟨zero_le_one,le_rfl⟩

theorem Timing.vanishes (i : Fin n) : (σ i).stop ∉ tsupport (mask ρ σ) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hs : (σ i).stop ∈ Icc ((σ i).stop-h/2) ((σ i).stop+h/2) :=
    ⟨by linarith [m.step],by linarith [m.step]⟩
  filter_upwards [m.single_mask hs,Metric.ball_mem_nhds (σ i).stop (pow_pos (m.positive i) 2)]
    with t he ht
  rw [he,cut_one (m.positive i) (by simpa only [Metric.mem_ball,Real.dist_eq] using
    (Metric.mem_ball.mp ht).le),sub_self]
  rfl

end SingleControl.Clock
