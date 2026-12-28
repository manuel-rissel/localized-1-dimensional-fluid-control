module
public import SingleControl.ClockSchedule
public import SingleControl.ConeRamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # A smooth mask that leaves every center free -/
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

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def cut (ρ e t : ℝ) := bump ((t-e)/ρ^2)

def box (ρ e : ℝ) := Icc (e-2*ρ^2) (e+2*ρ^2)

theorem cut_smooth (ρ e : ℝ) : ContDiff ℝ ∞ (cut ρ e) :=
  bump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem cut_one (hr : 0 < ρ) (ht : |t-x| ≤ ρ^2) : cut ρ x t = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos hr 2)]
  exact (div_le_one (pow_pos hr 2)).mpr ht

theorem cut_support (hr : 0 < ρ) (x : ℝ) : tsupport (cut ρ x) ⊆ box ρ x := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  have he : |(y-x)/ρ^2| < 2 := by
    by_contra! hn
    exact hy (bump.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hn))
  rw [abs_div,abs_of_pos (pow_pos hr 2),div_lt_iff₀ (pow_pos hr 2),abs_lt] at he
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

theorem cut_range (ρ x t : ℝ) : cut ρ x t ∈ Icc (0:ℝ) 1 :=
  ⟨bump.nonneg,bump.le_one⟩

def mask (ρ : ℝ) (σ : Fin n → Pulse.Slot) (t : ℝ) :=
  1 - ∑ j, cut ρ (σ j).stop t

theorem mask_smooth (ρ : ℝ) (σ : Fin n → Pulse.Slot) : ContDiff ℝ ∞ (mask ρ σ) :=
  contDiff_const.sub (ContDiff.sum (fun _ _ => cut_smooth _ _))

end SingleControl.Clock
