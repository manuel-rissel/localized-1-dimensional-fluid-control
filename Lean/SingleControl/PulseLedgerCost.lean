module

public import SingleControl.PulseLedgerData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The two active-slot costs in the kinetic estimate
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

namespace Kinetic
variable (a : Kinetic γ h β C p S l B F u R U d)
include a

theorem work (dom : Domain Ω Γ) (hb : Bounded B M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ r in Ioc 0 t, ‖pulseField p R r‖*‖val Ω (u r)‖) ≤
      2*C^2 * cost h p S (energy dom M p F u R U d) t := by
  let E := energy dom M p F u R U d
  have hv : MemLp (fun r => val Ω (u r)) 2 (time T) := (val Ω).comp_memLp' (Lp.memLp u)
  refine (a.field.work hv ht (peak p E t) (a.at_peak dom hb ht)
    (fun i => sqrt_nonneg _)).trans ?_
  rw [cost,History.cost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := a.schedule.step
  have h₂ := a.sample_nn i
  refine (mul_le_mul_of_nonneg_right (a.mass i) (sqrt_nonneg _)).trans ?_
  change 2*C^2*h*(1+S i)*peak p E t i ≤
    2*C^2*(h*((1+S i)*peak p E t i+(1+S i)+1+h*(1+S i)^2))
  rw [mul_assoc (2*C^2),mul_assoc (2*C^2),mul_assoc h]
  gcongr
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right zero_le_one)).trans (le_add_of_nonneg_right (by positivity))

theorem jumps (dom : Domain Ω Γ) (hb : Bounded B M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ i ∈ arrived (ends p) t, max (jumpWork (ends p) d U i) 0) ≤
      jumpFactor Ω C * cost h p S (energy dom M p F u R U d) t := by
  let E := energy dom M p F u R U d
  have hs : arrived (ends p) t ⊆ arrived (begins p) t := by
    intro i hi
    exact mem_arrived.mpr ((sub_le_self _ (sq_nonneg _)).trans ((mem_arrived (τ := ends p)).mp hi))
  rw [cost,History.cost,Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hs ?_)
  · intro i hi
    have hi' := mem_arrived.mp hi
    refine a.jump i _ (sqrt_nonneg _) ?_
    have h₁ := a.schedule.first i (Finset.mem_univ _)
    have h₂ := a.schedule.order i (Finset.mem_univ _)
    have h₃ := mul_pos a.schedule.gap a.schedule.step
    rw [peak,min_eq_right hi']
    exact (Real.le_sqrt (norm_nonneg _) (en_nonneg dom M _)).mpr
      (a.point dom hb _ ⟨by linarith,hi'.trans ht.2⟩)
  · intro i _ _
    have := a.sample_nn i
    have := a.schedule.step
    have := a.nn
    unfold peak jumpFactor
    positivity

end Kinetic
end SingleControl.Pulse.Cartesian
