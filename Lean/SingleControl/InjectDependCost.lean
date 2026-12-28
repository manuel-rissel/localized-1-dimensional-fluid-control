module
public import SingleControl.InjectDependSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A pointwise stability coefficient depending only on the reference trajectory -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {dom : Domain Ω Γ} {a b e : ℝ → ℝ}
  {u v : Scalar Ω} {V Dg : H Ω} {L : Lift Ω ψ} {Y : ℝ → H Ω} {δ : ℝ}


variable {c k : ℝ}

def weight (L : Lift Ω ψ) := 2*(1+‖L.q‖^2)

theorem perturbation (u v : Scalar Ω) (L : Lift Ω ψ) (hc : |c| ≤ δ) :
    ‖u-v‖^2 ≤ weight L * (‖u-v-c • L.q‖^2 + δ^2) := by
  have h := sum_squares (u-v-c • L.q) (c • L.q)
  rw [sub_add_cancel,norm_smul,mul_pow,Real.norm_eq_abs] at h
  refine h.trans ?_
  unfold weight
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc 2)
    (sq_nonneg ‖L.q‖),mul_nonneg (sq_nonneg ‖L.q‖) (sq_nonneg ‖u-v-c • L.q‖),sq_nonneg δ]

theorem scaled_perturbation (u v : Scalar Ω) (L : Lift Ω ψ) (hc : |c| ≤ δ) (hd : δ ≤ 1) :
    c^2 * ‖u‖^2 ≤ 2*(weight L + ‖v‖^2) * (‖u-v-c • L.q‖^2 + δ^2) := by
  have h := sum_squares (u-v) v
  rw [sub_add_cancel] at h
  have h₁ : c^2 ≤ δ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h₂ : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hc.trans hd) 2
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  nlinarith only [perturbation u v L hc,mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖u-v‖),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖v‖),
    mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖u-v-c • L.q‖)]

def coefficient (dom : Domain Ω Γ) (L : Lift Ω ψ) (K : ℝ) (v : Scalar Ω) :=
  4*((K*factor dom*weight L*scalarFour v^2 +
    (K*factor dom*scalarFour L.q^2*2)*(weight L + ‖v‖^2)) + (‖L.V‖^2+‖L.D‖^2))

theorem coefficient_nonneg (dom : Domain Ω Γ) (L : Lift Ω ψ) (hk : 0 ≤ K) (v : Scalar Ω) :
    0 ≤ coefficient dom L K v := by
  have hf := factor_nonneg dom
  unfold coefficient weight
  positivity

theorem coefficient_integrable (dom : Domain Ω Γ) (L : Lift Ω ψ) (K : ℝ)
    (hw : Mixed S B w) (hc : ContinuousOn w (Icc 0 S)) :
    IntegrableOn (fun t => coefficient dom L K (w t)) (Icc 0 S) :=
  (((hw.integrable.const_mul _).add (((continuousOn_const.add (hc.norm.pow 2)).integrableOn_compact
    isCompact_Icc).const_mul _)).add (integrable_const _)).const_mul _

theorem residual_bound (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hv : MemLp ⇑v 4 μ) (hq : MemLp ⇑L.q 4 μ) (hc : |c| ≤ δ) (hk : |k| ≤ δ)
    (hd : δ ≤ 1) (u : Scalar Ω) :
    ‖residual dom L u v c k‖^2 ≤ coefficient dom L K v * (‖u-v-c • L.q‖^2 + δ^2) := by
  have hK := l.nonneg
  have hf := factor_nonneg dom
  let P₀ := ‖u-v-c • L.q‖^2 + δ^2
  have h₁ := (advection_bound dom l (u-v) hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (perturbation u v L hc) (by positivity)) (sq_nonneg _))
  have h₂ : ‖c • advection dom u L.q‖^2 ≤ (K*factor dom*scalarFour L.q^2*2)*
      (weight L+‖v‖^2)*P₀ := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have h := mul_le_mul_of_nonneg_left (scaled_perturbation u v L hc hd)
      (show 0 ≤ K*factor dom*scalarFour L.q^2 by positivity)
    exact (mul_le_mul_of_nonneg_left (advection_bound dom l u hq) (sq_nonneg c)).trans
      (by unfold P₀; linarith only [h])
  have hl (x : H Ω) {a : ℝ} (ha : |a| ≤ δ) : ‖a • x‖^2 ≤ ‖x‖^2 * P₀ := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) ha 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg _)
  have h₃ := sum_squares (k • L.V) (-(c • L.D))
  rw [norm_neg,← sub_eq_add_neg] at h₃
  refine (sum_squares _ _).trans ?_
  have hh := sum_squares (advection dom (u-v) v) (c • advection dom u L.q)
  have h₄ := hl L.V hk
  have h₅ := hl L.D hc
  unfold coefficient
  unfold P₀ at h₂ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅,hh]

end SingleControl.Injection
