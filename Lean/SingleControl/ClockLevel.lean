module
public import SingleControl.ClockTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Uniform estimates for the compensated level -/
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

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}
open Planar.ArcControl SingleControl.JointWall
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {g₀ g₁ g' : Signals c T} {L : Type} [TopologicalSpace L]
  {D : K → ℝ → ℝ}

theorem level_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (level T a ρ d σ f) := adjusted_smooth hf _

theorem level_off (ha : 0 < a) (has : a ≤ s) (ht : s ≤ t) (hf : f t = 0) :
    level T a ρ d σ f t = 0 := by
  have hh : refund a t = 0 := (refund_null ha (has.trans ht)).eq_of_nhds
  simp [level,adjusted,hf,hh]

theorem levels_bounded (a d M T : ℝ) (hm : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {n : ℕ} {h b ρ : ℝ} {σ : Fin n → Pulse.Slot} {f : ℝ → ℝ},
      Timing T a b h ρ σ → n*(4*ρ^2)*M ≤ 1 → Continuous f →
      (∀ t ∈ Icc 0 T, |f t| ≤ M) → ∀ t ∈ Icc 0 T, |level T a ρ d σ f t| ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (refund_smooth a).continuous.continuousOn
  refine ⟨M+(1+|d|)*|B|,by positivity,?_⟩
  intro n h b ρ σ f m hs hf hM t ht
  have hi := m.loss_bound hf hm hM (right_mem_Icc.mpr m.time_pos.le)
  simp only [level,adjusted,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hM _ ht))
    (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hi.trans hs) le_rfl)) ?_
      (abs_nonneg _) (by positivity))
  · rw [abs_of_nonneg (m.mask_range t).1]
    exact (m.mask_range t).2
  · rw [← Real.norm_eq_abs]
    exact (hB t ht).trans (le_abs_self _)

end SingleControl.Clock
