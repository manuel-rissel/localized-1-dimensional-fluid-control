module
public import SingleControl.MeshPulseCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Variation budget on one sampling interval -/
@[expose] public noncomputable section
namespace SingleControl.Mesh.Energy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000

open SingleControl.Cone.Rough (time)
variable {Ω Γ : Set Plane} {s : Slot} {T g A B C X : ℝ}
  {dom : Domain Ω Γ} {z : Scalar Ω} {V : H Ω} {a b : ℝ → ℝ}

theorem toll_budget (z : Scalar Ω) (V : H Ω) (dom : Domain Ω Γ)
    (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : Continuous b) (hb : Function.support b ⊆ s.window)
    (hm : (∫ t in Flux.times s.stop s.r, ‖b t‖) ≤ X)
    (hv : (∫ t in Icc (origin s g) s.stop, |deriv a t|) ≤ X) :
    (∫ r in Icc 0 (span s g), toll dom z V A B C (b (shift s g r)) (deriv a (shift s g r))) ≤
      totalToll dom z V A B C T X := by
  have hi : Continuous (shift s g) := continuous_const.add continuous_id
  have h₁ : IntegrableOn (fun _ => cost dom z V A B C) (Icc 0 (span s g)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h₂ : IntegrableOn (fun r => A*B*‖V‖*‖b (shift s g r)‖) (Icc 0 (span s g)) :=
    ((hc.comp hi).norm.integrableOn_Icc).const_mul _
  have h₃ : IntegrableOn (fun r => |deriv a (shift s g r)| * ‖z‖) (Icc 0 (span s g)) :=
    (((ha.continuous_deriv (by simp)).comp hi).abs.integrableOn_Icc).mul_const _
  have hh : span s g ≤ T := by unfold span; unfold origin at hz; linarith
  have hv' := (Slice.shifted (s := s) hg (fun t => |deriv a t|)).trans_le hv
  have hs : 0 ≤ span s g := add_nonneg hg (sq_nonneg _)
  have h₀ : 0 ≤ cost dom z V A B C := by unfold cost; positivity
  have h₁₂ : IntegrableOn (fun r => cost dom z V A B C + A*B*‖V‖*‖b (shift s g r)‖)
      (Icc 0 (span s g)) := h₁.add h₂
  unfold toll totalToll charge chargeBudget
  rw [integral_add h₁₂ h₃,integral_add h₁ h₂,integral_const_mul,
    pulse_budget hg hb,setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hs,
    smul_eq_mul,mul_comm (span s g),integral_mul_const]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh h₀)
    (mul_le_mul_of_nonneg_left hm (by positivity))) (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))

end SingleControl.Mesh.Energy
