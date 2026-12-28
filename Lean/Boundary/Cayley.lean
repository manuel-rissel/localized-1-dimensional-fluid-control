module
public import Boundary.NeumannChart
public import Mathlib.Analysis.Complex.Basic

/-!
# Rotated Cayley coordinates

The phase w fixes the image of infinity. The identity for the difference
of two squared distances characterizes the upper half-plane. Applying it
to the explicit inverse also proves that the inverse lands in that domain.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set Complex

def cayley (w z : ℂ) : ℂ := w * ((z - I) / (z + I))

theorem cayley_den {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp only [add_im,I_im,zero_im] at he
  linarith

theorem cayley_mem {w z : ℂ} (hw : ‖w‖ = 1) (hz : z + I ≠ 0) :
    cayley w z ∈ Metric.ball (0:ℂ) 1 ↔ 0 < z.im := by
  rw [Metric.mem_ball,dist_zero_right,cayley,norm_mul,hw,one_mul,norm_div,
    div_lt_one (norm_pos_iff.mpr hz),← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have he : ‖z+I‖ ^ 2 - ‖z-I‖ ^ 2 = 4*z.im := by
    have hp := Complex.sq_norm_sub_sq_re (z+I)
    have hm := Complex.sq_norm_sub_sq_re (z-I)
    simp only [add_re,sub_re,add_im,sub_im,I_re,I_im,add_zero,sub_zero] at hp hm
    linarith
  constructor <;> intro h <;> linarith

theorem cayley_holo (w : ℂ) :
    DifferentiableOn ℂ (cayley w) {z : ℂ | 0 < z.im} := by
  intro z hz
  exact (differentiableAt_const w).mul
    (((differentiableAt_id.sub (differentiableAt_const I)).div
      (differentiableAt_id.add (differentiableAt_const I)) (cayley_den hz))) |>.differentiableWithinAt

/-- The rational inverse, defined on the disc for every unit phase. -/
def uncayley (w y : ℂ) : ℂ := I * ((w+y)/(w-y))

theorem cayley_inverse {w y : ℂ} (hw : ‖w‖ = 1) (hy : y ∈ Metric.ball (0:ℂ) 1) :
    0 < (uncayley w y).im ∧ cayley w (uncayley w y) = y := by
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have hwy : w - y ≠ 0 := by
    rw [Metric.mem_ball,dist_zero_right] at hy
    intro h
    rw [← sub_eq_zero.mp h,hw] at hy
    exact lt_irrefl _ hy
  have hd : uncayley w y + I ≠ 0 := by
    rw [show uncayley w y + I = 2*I*w/(w-y) by unfold uncayley; field_simp; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hw₀) hwy
  have he : cayley w (uncayley w y) = y := by
    rw [cayley,← mul_div_assoc,div_eq_iff hd]
    unfold uncayley
    field_simp
    ring
  exact ⟨(cayley_mem hw hd).mp (by rwa [he]),he⟩

theorem cayley_bij {w : ℂ} (hw : ‖w‖ = 1) :
    Set.BijOn (cayley w) {z : ℂ | 0 < z.im} (Metric.ball (0:ℂ) 1) := by
  refine ⟨fun _ hz => (cayley_mem hw (cayley_den hz)).mpr hz,?_,?_⟩
  · intro x hx y hy h
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
    have he := (div_eq_div_iff (cayley_den hx) (cayley_den hy)).mp
      (mul_left_cancel₀ hw₀ h)
    apply mul_right_cancel₀ (show (2:ℂ)*I ≠ 0 from mul_ne_zero two_ne_zero Complex.I_ne_zero)
    linear_combination he
  · intro y hy
    exact ⟨uncayley w y,cayley_inverse hw hy⟩

end LocalizedBoundary.HalfPlane
