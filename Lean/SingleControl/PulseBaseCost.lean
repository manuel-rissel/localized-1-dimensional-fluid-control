module

public import SingleControl.PulseFixedEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform variation of the background rate
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T M K h γ β C : ℝ}
  {B : V Ω T →L[ℝ] Load Ω T} {R : ι → ℝ → H Ω} {u : V Ω T}
  {l : VelocityInterpolation Ω K} {F : Load Ω T} {U : ℝ → H Ω}
  {d : ι → H Ω} {S : ι → ℝ} {dom : Domain Ω Γ}

private theorem convection_abs (l : VelocityInterpolation Ω K) (x z : X Ω) :
    |convectionForm l x x z| ≤ 2*‖z‖*(|K| * ‖val Ω x‖ * ‖curl Ω x‖) := by
  have hb (i : Fin 2) : |⟪z.val i.succ,l.row i x x⟫_ℝ| ≤
      ‖z‖ * (|K| * ‖val Ω x‖ * ‖curl Ω x‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (PiLp.norm_apply_le z.val i.succ)
      ((l.stress_estimate i x le_rfl).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  rw [convectionForm,Fin.sum_univ_two,abs_neg,two_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb 0) (hb 1))

def inverseNorm (dom : Domain Ω Γ) := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖

def rateCost (dom : Domain Ω Γ) (K M : ℝ) := 1 + 2*inverseNorm dom*(|K| *M) + inverseNorm dom

private theorem raw_estimate {H W V Z R L A D : ℝ}
    (hH : H ≤ V*W + 2*Z*(A*D*W) + L*Z)
    (hv : 0 ≤ V) (hw : 0 ≤ W) (hz : Z ≤ R*V)
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hd : 0 ≤ D) (hl : 0 ≤ L) (hm : D ≤ M) :
    H ≤ (1+2*R*(A*M)+R)*(1+W^2+L^2)*V := by
  have hM := hd.trans hm
  have hx := mul_le_mul_of_nonneg_left hz hl
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm ha) hw)
    (by positivity) (by positivity)
  have h₂ : W ≤ 1+W^2+L^2 := by nlinarith [sq_nonneg (W-1/2),sq_nonneg L]
  have h₃ : L ≤ 1+W^2+L^2 := by nlinarith [sq_nonneg (L-1/2),sq_nonneg W]
  refine hH.trans ((add_le_add (add_le_add le_rfl h₁) hx).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h₂ hv,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*R*(A*M)*V by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ R*V by positivity)]

theorem rhs_abs_bound (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u : V Ω T) (F : Load Ω T) (w : Scalar Ω) (t : ℝ) (hm : ‖val Ω (u t)‖ ≤ M) :
    ‖rhs l 1 u F t (reconstruction dom.curl_bijective w)‖ ≤
      rateCost dom K M * (1+‖curl Ω (u t)‖^2+‖F t‖^2)*‖w‖ := by
  let z := reconstruction dom.curl_bijective w
  have h := velocityRHS_apply l 1 0 u t z
  rw [Pi.zero_apply,inner_zero_right,one_mul,show curl Ω z = w from
    curl_reconstruction dom.curl_bijective w] at h
  have he : rhs l 1 u F t z =
      0-⟪w,curl Ω (u t)⟫_ℝ-convectionForm l (u t) (u t) z + F t z :=
    congrArg (fun x => x + F t z) h
  have hz : ‖z‖ ≤ inverseNorm dom*‖w‖ :=
    (reconstruction dom.curl_bijective).toContinuousLinearMap.le_opNorm _
  refine raw_estimate ?_ (norm_nonneg w) (norm_nonneg _) hz
    (norm_nonneg (reconstruction dom.curl_bijective).toContinuousLinearMap)
    (abs_nonneg K) (norm_nonneg _) (norm_nonneg (F t)) hm
  rw [Real.norm_eq_abs,he,zero_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((F t).le_opNorm z))
  refine (abs_sub _ _).trans (add_le_add ?_ (convection_abs l _ _))
  rw [abs_neg]
  exact abs_real_inner_le_norm _ _

end SingleControl.Pulse.Cartesian
