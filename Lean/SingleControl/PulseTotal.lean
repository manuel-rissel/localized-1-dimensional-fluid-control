module

public import SingleControl.PulseNonlinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Integrated drift and residual in an ordinary pulse

The drift contribution has the first power of the radius by the exact
change of time in the L¹ norm of the signed scalar signal.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Flux
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {A Γ : Set Plane} {D S B : ℝ} {s : Slot}
  {dom : Domain (interior A) Γ} {P z : ℝ → Scalar (interior A)}
  {Y : ℝ → H (interior A)} {W : H (interior A)}

theorem integral_signal (s : Slot) :
    (∫ t in times s.stop s.r, ‖s.signal t‖) = s.bound := by
  have hz : 1 + (s.stop-s.r^2-s.stop)/s.r^2 = 0 := by
    rw [sub_right_comm,sub_self,zero_sub,neg_div,div_self (pow_ne_zero 2 s.pos.ne')]
    ring
  rw [times,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_le_self _ (sq_nonneg s.r))]
  simp only [Slot.signal,Slot.phase,norm_mul,norm_div,Real.norm_eq_abs s.A,
    Real.norm_eq_abs s.r,abs_of_pos s.pos]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right
      (fun v : ℝ => ‖s.shape (1+v/s.r^2)‖) s.stop,
    intervalIntegral.integral_comp_div (fun w : ℝ => ‖s.shape (1+w)‖)
      (pow_ne_zero 2 s.pos.ne'),
    intervalIntegral.integral_comp_add_left (fun x => ‖s.shape x‖) 1,smul_eq_mul,
    hz,sub_self,zero_div,add_zero,Slot.bound,mass]
  have := s.pos.ne'
  field_simp

def total (dom : Domain (interior A) Γ) (s : Slot) (P z : ℝ → Scalar (interior A))
    (Y : ℝ → H (interior A)) (W : H (interior A)) (t : ℝ) :=
  s.signal t • term (z t) W + residual dom (P t) (z t) (Y t)

local notation "τ" => volume.restrict (times s.stop s.r)

theorem Bounds.total_bound (h : Bounds dom P z Y s.r s.stop S D)
    (hB : 0 ≤ B) (hW : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ B)
    (hZ : AEStronglyMeasurable z τ) (hz : ∀ᵐ t ∂τ, ‖z t‖ ≤ S) :
    Integrable (total dom s P z Y W) τ ∧
    (∫ t, ‖total dom s P z Y W t‖ ∂τ) ≤
      B*S*s.bound + D*(1+S)*s.r*√√s.r := by
  let F := fun t => s.signal t • term (z t) W
  have ht : AEStronglyMeasurable F τ :=
    s.smooth.continuous.aestronglyMeasurable.smul
      (measurable aestronglyMeasurable_const hZ
        (Eventually.of_forall (fun t => (bounded (z t) hB hW).1)))
  have he : ∀ᵐ t ∂τ, ‖F t‖ ≤ B*S*‖s.signal t‖ := by
    filter_upwards [hz] with t h'
    unfold F
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((bounded (z t) hB hW).2.trans
      (mul_le_mul_of_nonneg_left h' hB)) (norm_nonneg _)
  have hi : Integrable (fun t => B*S*‖s.signal t‖) τ :=
    (s.smooth.continuous.norm.integrableOn_Icc).const_mul _
  have hf := hi.mono' ht he
  have hh := integral_mono_ae hf.norm hi he
  rw [integral_const_mul,integral_signal] at hh
  exact ⟨hf.add h.first,(sum_first hf h.first).trans (add_le_add hh h.firstBound)⟩

end SingleControl.Pulse.Cartesian.Flux
