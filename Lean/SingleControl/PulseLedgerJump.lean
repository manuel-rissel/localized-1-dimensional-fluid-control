module

public import SingleControl.PulseLedgerFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The work through a jump, measured at the outgoing velocity

The identity uses the final velocity in the displacement term. The
cross term with the packet is estimated using its Dirichlet potential.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ρ C S h M : ℝ}
  {dom : Domain Ω Γ} {p z w : Scalar Ω}

def jumpFactor (Ω : Set Plane) (C : ℝ) := 2*C + 2*C^2*(√(volume.real Ω)+1)

private theorem jump_arithmetic {v r k a : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hS : 0 ≤ S) (hM : 0 ≤ M) (hr : ρ ≤ C*h) (hv : 0 ≤ v)
    (he : r ≤ C*h*S*M) (hb : k ≤ C*ρ*v*S) (ha : a ≤ C*ρ) :
    2*(r+k+a) ≤ (2*C + 2*C^2*(v+1))*(h*((1+S)*M+(1+S)+1+h*(1+S)^2)) := by
  have hk := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC) hv) hS)
  have hi := ha.trans (mul_le_mul_of_nonneg_left hr hC)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he hk) hi) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_sub_nonneg
  ring_nf
  positivity

theorem PhysicalBounds.outgoing (q : PhysicalBounds dom ρ C p) (hh : 0 ≤ h) (hS : 0 ≤ S)
    (hM : 0 ≤ M) (hr : ρ ≤ C*h) (hw : ‖w‖ ≤ S)
    (hd : ‖recover dom (w-z)‖ ≤ C*h*S) (hu : ‖recover dom (w+p)‖ ≤ M) :
    max (‖recover dom (w+p)‖^2 - ‖recover dom z‖^2) 0 ≤
      jumpFactor Ω C*(h*((1+S)*M+(1+S)+1+h*(1+S)^2)) := by
  have hC := q.nn
  have hρ := q.pos
  have h₁ := (real_inner_le_norm _ _).trans (mul_le_mul hd hu (norm_nonneg _) (by positivity))
  have h₂ := (le_abs_self _).trans ((q.dual w).trans (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ C*ρ*√(volume.real Ω) by positivity)))
  have he := jump_arithmetic hC hh hS hM hr (sqrt_nonneg _) h₁ h₂ q.kinetic
  apply max_le
  · refine le_trans ?_ he
    have h₃ := sq_nonneg ‖recover dom z - recover dom (w+p)‖
    rw [norm_sub_sq_real] at h₃
    rw [map_sub,inner_sub_left,map_add,inner_add_right,real_inner_self_eq_norm_sq
      (recover dom w),inner_add_right (recover dom z),real_inner_comm (recover dom w)
        (recover dom p),norm_add_sq_real] at *
    linarith
  · unfold jumpFactor
    positivity

end SingleControl.Pulse.Cartesian
