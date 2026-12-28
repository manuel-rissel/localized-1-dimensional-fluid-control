module

public import SingleControl.PulseWeights
public import SingleControl.PulseJumpMotion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total variation cost of the velocity jumps

The first part uses the velocity displacement bound for the old fluid.
The second part uses the packet potential against the test curl. Using
only the kinetic norm of the incoming packet would give a square root
loss in each slot.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {h K C B D : ℝ} {dom : Domain Ω Γ} {S : ι → ℝ} {z v P : ι → Scalar Ω}

def jumpPair (dom : Domain Ω Γ) (z v P : ι → Scalar Ω) (w : Scalar Ω) (i : ι) : ℝ :=
  ⟪recover dom (v i + P i) - recover dom (z i),recover dom w⟫_ℝ

def jumpCost (dom : Domain Ω Γ) (K C B D : ℝ) (w : Scalar Ω) : ℝ :=
  D*(2*C)*‖recover dom w‖ + B*(K*C)*√(volume.real Ω)*‖w‖

theorem Weights.sum_jump (q : Weights h K C p S) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hv : ∀ i, ‖recover dom (v i - z i)‖ ≤ D*h*S i)
    (hp : ∀ i, PhysicalBounds dom (p i).r B (P i)) (w : Scalar Ω) :
    ∑ i, |jumpPair dom z v P w i| ≤ jumpCost dom K C B D w := by
  have he (i : ι) : |jumpPair dom z v P w i| ≤
      D * (h*S i) * ‖recover dom w‖ + B*(K*h)*√(volume.real Ω)*‖w‖ := by
    have hd : ‖recover dom (v i - z i)‖ ≤ D*(h*S i) := by rw [← mul_assoc]; exact hv i
    have hm := mul_le_mul_of_nonneg_left (q.radius i) hB
    rw [jumpPair,← map_sub,show v i + P i - z i = (v i-z i)+P i by abel,
      map_add,inner_add_left]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    · exact ((hp i).dual w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (sqrt_nonneg _)) (norm_nonneg _))
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib,jumpCost]
  apply add_le_add
  · rw [← Finset.sum_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.sum_peak hD) (norm_nonneg _)
  · rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q.count q.factor) hB)
      (sqrt_nonneg _)) (norm_nonneg _)

end SingleControl.Pulse.Cartesian
