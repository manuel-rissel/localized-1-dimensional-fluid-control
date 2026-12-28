module
public import SingleControl.ClockBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Nonnegative correction profiles over the same signed train -/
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

def extra (w : ℝ → ℝ) (σ : Fin n → Pulse.Slot) (am : Fin n → ℝ) :=
  Mesh.total (wallTrain w σ am)

theorem extra_nonneg (hw : Calibration.Preparation w) (h : ∀ i, |am i * x| ≤ 1) (t : ℝ) :
    0 ≤ -normalShift w σ t + extra w σ am t * x := by
  unfold normalShift extra Mesh.total
  rw [Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ - -gamma w (σ i).stop (σ i).r t + am i * gamma w (σ i).stop (σ i).r t * x
  rw [neg_neg,mul_right_comm]
  rw [add_comm,← neg_le_iff_add_nonneg]
  · have hi := mul_le_mul_of_nonneg_right (abs_le.mp (h i)).1 (gamma_nonnegative hw (σ i) t)
    simpa using hi

theorem extra_zero (ht : t ∉ cover w σ) (am : Fin n → ℝ) :
    extra w σ am t = 0 := by
  unfold extra Mesh.total
  apply Finset.sum_eq_zero
  intro i _
  have hi : gamma w (σ i).stop (σ i).r t = 0 :=
    by_contra fun h => ht (mem_iUnion.mpr ⟨i,subset_tsupport _ h⟩)
  change am i * gamma w (σ i).stop (σ i).r t = 0
  rw [hi,mul_zero]

end SingleControl.Clock
