module
public import SingleControl.ImpulseGeneralExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform Lipschitz bound on the sum of incoming moments -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {p : ι → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Calibration (Grid derivative weighted integrated signedSamples)
variable {β : ℝ} {q : Cut dom T T γ h β C p l G P}


open SingleControl.Calibration (fresh)

theorem incoming_bound (q : Cut dom T T γ h β C p l G P) (i : ι)
    (w : Scalar (interior A)) :
    |⟪recover dom (q.incoming i),recover dom w⟫_ℝ| ≤
      (C*C*√(volume.real (interior A))*‖w‖)*h := by
  exact ((q.packet i).dual _).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q.radius i) q.nn)
      (sqrt_nonneg _)) (norm_nonneg _)).trans_eq (by ring))

theorem incoming_lip (a : Prepared q D L N) (t : ℝ) (u v : Scalar (interior A)) :
    |fresh dom p q.incoming t u - fresh dom p q.incoming t v| ≤
      C*C*√(volume.real (interior A))*N*‖u-v‖ := by
  rw [fresh,fresh,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc := q.nn
  rw [mul_right_comm _ N]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.uniform.weights.count (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · rw [← inner_sub_right,← map_sub]
    exact incoming_bound q i (u-v)
  rw [sub_zero,abs_zero]
  have := q.schedule.step
  positivity

end SingleControl.ImpulseGeneral
