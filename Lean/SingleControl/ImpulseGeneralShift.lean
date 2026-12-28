module
public import SingleControl.ImpulseGeneralAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The expansion of a variable partial transport on a finite space of vector fields -/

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
variable {η : Type} [Fintype η]

/-- Fixed multipliers span the prescribed fields. The theorem does not require
independence of the chosen generators. -/
structure Fields (Ω : Set Plane) (η : Type) where
  value : η → Plane → Plane
  op : η → Scalar Ω →L[ℝ] H Ω
  acts : ∀ j u, ⇑(op j u) =ᵐ[volume.restrict Ω] fun x => u x • vector (value j x)

def movedSum (dom : Domain (interior A) Γ) (p : ι → Slot) (old : ι → Scalar (interior A))
    (h t : ℝ) (v : Fields (interior A) η) (w : η → ι → ℝ) (z : Scalar (interior A)) :=
  ∑ j, pointSum p old h t (w j) (derivative dom (v.op j) z)

theorem moved_lip (dom : Domain (interior A) Γ)
    {S : ι → ℝ} {old : ι → Scalar (interior A)} (b : Weights h N N p S) (ho : ∀ i, ‖old i‖ ≤ S i)
    (v : Fields (interior A) η) {w : η → ι → ℝ} (t : ℝ)
    (hr : 0 ≤ R) (hw : ∀ j i, |w j i| ≤ R) (d e : Scalar (interior A)) :
    |movedSum dom p old h t v w d - movedSum dom p old h t v w e| ≤
      (∑ j, R*(2*N)*‖derivative dom (v.op j)‖)*‖d-e‖ := by
  rw [movedSum,movedSum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (point_lip b ho hr (hw j) _ _).trans ?_
  rw [← map_sub,mul_assoc (R*(2*N))]
  exact mul_le_mul_of_nonneg_left ((derivative dom (v.op j)).le_opNorm _)
    (mul_nonneg hr (mul_nonneg (by norm_num) b.factor))

theorem shift_one {S D : Set Plane} {F : Plane → Plane} {q : Plane → ℝ} {H₀ : ℝ}
    {old moved z d : Scalar (interior A)} (step : Step (interior A) S D F H₀)
    (hm : Moves S D F old moved)
    (hz : ⇑(potentialMap dom z) =ᵐ[volume.restrict (interior A)] q)
    (hd : Motion.testShift S F q =ᵐ[volume.restrict (interior A)] fun x => h*d x) :
    ⟪recover dom (moved-old),recover dom z⟫_ℝ = -(h*⟪old,d⟫_ℝ) := by
  have he := step.dual hm hz.symm
  rw [potential_pairing,real_inner_comm (recover dom (moved-old))] at he
  rw [← neg_eq_iff_eq_neg,he,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  rw [hx,Real.inner_apply]
  ring

theorem variable_shift {old moved : ι → Scalar (interior A)} {S : ι → ℝ}
    {e : ι → Scalar (interior A)} {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ i, ‖e i‖ ≤ ε)
    (v : Fields (interior A) η) (w : η → ι → ℝ) (z : Scalar (interior A)) (t : ℝ)
    (hw : Weights h N N p S) (ho : ∀ i, ‖old i‖ ≤ S i)
    (hs : ∀ i, ⟪recover dom (moved i-old i),recover dom z⟫_ℝ =
      -(h*⟪old i,(∑ j, w j i • derivative dom (v.op j) z) + e i⟫_ℝ)) :
    |Calibration.shifted dom p old moved t z + movedSum dom p old h t v w z| ≤
      (2*N)*ε := by
  rw [Calibration.shifted,movedSum]
  simp only [pointSum]
  rw [Finset.sum_comm (s := Finset.univ (α := η)),← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw.sum_peak hε)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ht : (p i).stop ≤ t
  · simp only [ht,ite_true,hs,inner_add_right,inner_sum,real_inner_smul_right]
    have heq : ∑ j, w j i * (h*⟪old i,derivative dom (v.op j) z⟫_ℝ) =
        h*∑ j, w j i * ⟪old i,derivative dom (v.op j) z⟫_ℝ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [heq,mul_add,neg_add_rev,add_assoc,neg_add_cancel,add_zero,abs_neg,
      abs_mul,abs_of_pos hw.step,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (ho i) (he i) (norm_nonneg _) (hw.peak _))) hw.step.le
  · simp only [ht,ite_false,mul_zero,Finset.sum_const_zero,zero_add,abs_zero]
    exact mul_nonneg (mul_nonneg hw.step.le (hw.peak _)) hε

end SingleControl.ImpulseGeneral
