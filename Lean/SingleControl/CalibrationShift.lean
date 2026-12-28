module
public import SingleControl.CalibrationImpulse
public import SingleControl.CalibrationAdjoint
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Old-fluid jump error on each mesh -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 850000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {old moved : ι → Scalar (interior A)} {S : ι → ℝ} {N : ℝ}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}


def weighted (p : ι → Slot) (old : ι → Scalar (interior A)) (h t : ℝ) (d : Scalar (interior A)) :=
  h * ∑ i, if (p i).stop ≤ t then ⟪old i,d⟫_ℝ else 0

theorem weighted_bound (w : Weights h N N p S) (ho : ∀ i, ‖old i‖ ≤ S i)
    (t : ℝ) (d : Scalar (interior A)) : |weighted p old h t d| ≤ (2*N)*‖d‖ := by
  have h₀ := w.step
  rw [weighted,abs_mul,abs_of_pos h₀]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h₀.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w.sum_peak (norm_nonneg _))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h₀.le
  split_ifs
  · rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ho i) (norm_nonneg _))
  rw [abs_zero]
  exact mul_nonneg ((norm_nonneg _).trans (ho i)) (norm_nonneg _)

theorem weighted_sub (p : ι → Slot) (old : ι → Scalar (interior A)) (h t : ℝ) (a b : Scalar (interior A)) :
    weighted p old h t a - weighted p old h t b = weighted p old h t (a-b) := by
  rw [weighted,weighted,weighted,← mul_sub,← Finset.sum_sub_distrib]
  refine congrArg (h * ·) (Finset.sum_congr rfl fun i _ => ?_)
  split_ifs <;> simp [inner_sub_right]

theorem shift_lip (w : Weights h N N p S) (hc : 0 ≤ C)
    (hd : ∀ i, ‖recover dom (moved i-old i)‖ ≤ C*h*S i)
    (t : ℝ) (a b : Scalar (interior A)) :
    |shifted dom p old moved t a - shifted dom p old moved t b| ≤
      C*(2*N)*‖recover dom‖*‖a-b‖ := by
  rw [shifted,shifted,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w.sum_peak hc) (norm_nonneg _)) (norm_nonneg _))
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : 0 ≤ S i := w.peak i
  have hh := w.step
  split_ifs
  · rw [← inner_sub_right,← map_sub,← Real.norm_eq_abs,← mul_assoc,mul_assoc (C*h*S i)]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hd i) ((recover dom).le_opNorm _) (norm_nonneg _) (by positivity))
  simp only [sub_zero,abs_zero]
  positivity

theorem shift_exact {U R : Set Plane} {F : Plane → Plane} {Y : ℝ} {q : Plane → ℝ}
    {d w : Scalar (interior A)}
    (s : Motion.Step (interior A) U R F Y)
    (m : ∀ i, Motion.Moves U R F (old i) (moved i))
    (hw : ⇑(potentialMap dom w) =ᵐ[volume.restrict (interior A)] q)
    (hd : Motion.testShift U F q =ᵐ[volume.restrict (interior A)] fun x => h*d x)
    (p : ι → Slot) (t : ℝ) :
    shifted dom p old moved t w = -weighted p old h t d := by
  rw [shifted,weighted,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · have he := s.dual (m i) hw.symm
    rw [potential_pairing,real_inner_comm (recover dom (moved i - old i))] at he
    rw [← neg_eq_iff_eq_neg,he,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx,Real.inner_apply]
    ring
  simp

end SingleControl.Calibration
