module

public import SingleControl.PulseLiftWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integrated cost of transporting the lift

The highest pulse amplitude enters only linearly and only through the
size of the lift gradient. Its time integral is controlled by slot mass.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {U z W ψ : Scalar Ω} {G D V P H₀ : H Ω}
  {A B C R a b e : ℝ} {dom : Domain Ω Γ}

def factor (dom : Domain Ω Γ) (A B : ℝ) := A*B*‖recover dom‖

def cost (dom : Domain Ω Γ) (z : Scalar Ω) (V : H Ω) (A B C : ℝ) :=
  A*B*(‖recover dom‖*(A*‖z‖)+Real.sqrt C+A*‖V‖)+A*‖z‖

def charge (dom : Domain Ω Γ) (z : Scalar Ω) (V : H Ω) (A B C b : ℝ) :=
  cost dom z V A B C + (A*B*‖V‖)*‖b‖

theorem charge_nonneg (dom : Domain Ω Γ) (z : Scalar Ω) (V : H Ω)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (C b : ℝ) :
    0 ≤ charge dom z V A B C b := by unfold charge cost; positivity

theorem air_bound (ha : |a| ≤ A) (hw : ‖recover dom (W - (U+a • z))‖^2 ≤ C) :
    ‖air dom W V (a+b)‖ ≤ ‖recover dom‖*(‖U‖+A*‖z‖)+Real.sqrt C+(A+‖b‖)*‖V‖ := by
  have hu : ‖U+a • z‖ ≤ ‖U‖+A*‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hw' : ‖recover dom W‖ ≤ ‖recover dom‖*(‖U‖+A*‖z‖)+Real.sqrt C := by
    have he := add_sub_cancel (recover dom (U+a • z)) (recover dom W)
    rw [← he,← map_sub]
    exact (norm_add_le _ _).trans (add_le_add (((recover dom).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (Real.le_sqrt_of_sq_le hw))
  refine (norm_add_le _ _).trans (add_le_add hw' ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le a b).trans
    (add_le_add (by rwa [Real.norm_eq_abs]) le_rfl)) (norm_nonneg _)

theorem lift_bound (h : Wind V) (hl : SmoothLift z D B) (hg : DirichletGraph U G)
    (hp : WeakPoisson z ψ H₀) (ha : |a| ≤ A) (he : |e| ≤ A)
    (hw : ‖recover dom (W - (U+a • z))‖^2 ≤ C) (hr : factor dom A B ≤ R) :
    |⟪G,a • Flux.term z (air dom W V (a+b)) + e • H₀⟫_ℝ| ≤
      ‖U‖*(charge dom z V A B C b + R*‖U‖) := by
  have hA := (abs_nonneg a).trans ha
  have hB := hl.nonneg
  have h₁ := hl.pairing (h.air_free dom W (a+b)) hg
  have h₂ := air_bound (V := V) (b := b) ha hw
  have h₃ := norm_inner_le_norm (𝕜 := ℝ) U z
  rw [Real.norm_eq_abs] at h₃
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hg.energy_test hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg]
  refine (add_le_add (mul_le_mul ha (h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ hB) (norm_nonneg _))) (abs_nonneg _) hA)
    (mul_le_mul he h₃ (abs_nonneg _) hA)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) (norm_nonneg _))
  unfold charge cost factor
  exact le_of_eq (by ring)

end SingleControl.Pulse.Cartesian.SlotEnergy
