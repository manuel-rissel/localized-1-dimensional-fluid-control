module
public import SingleControl.InjectLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic flux and its differences -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

def Cost (S : ℝ) (F : ℝ → H Ω) (R : ℝ) :=
  MemLp F 2 (volume.restrict (Icc 0 S)) ∧ work S F ≤ R

theorem Cost.mono (h : Cost S F R) (he : R ≤ A) : Cost S F A := ⟨h.1,h.2.trans he⟩

theorem Cost.add (h : Cost S F A) (g : Cost S G B) :
    Cost S (F+G) (2*(A+B)) := by
  have hi := h.1.integrable_norm_pow (p := 2) (by norm_num)
  have hj := g.1.integrable_norm_pow (p := 2) (by norm_num)
  have hk := (h.1.add g.1).integrable_norm_pow (p := 2) (by norm_num)
  have hu := integral_mono hk ((hi.add hj).const_mul 2) (fun t => by
    change ‖F t + G t‖^2 ≤ 2*(‖F t‖^2 + ‖G t‖^2)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖F t‖-‖G t‖)]))
  rw [integral_const_mul,integral_add' hi hj] at hu
  exact ⟨h.1.add g.1,hu.trans (mul_le_mul_of_nonneg_left (add_le_add h.2 g.2) (by norm_num))⟩

theorem Cost.congr (h : Cost S F A) (he : F =ᵐ[τ] G) : Cost S G A := by
  refine ⟨h.1.ae_eq he,le_trans ?_ h.2⟩
  exact (integral_congr_ae (he.symm.mono (fun _ h => by simp only [h]))).le

def nonlinear (dom : Domain Ω Γ) (P z : ℝ → Scalar Ω) :=
  (load dom P P + load dom P z) + (load dom z P + load dom z z)

def rhs (dom : Domain Ω Γ) (P z : ℝ → Scalar Ω) (F : ℝ → H Ω) :=
  nonlinear dom P z + fun t => turnField Ω (F t)

def lengthFactor (S : ℝ) := ladyConstant * Real.sqrt S

def budget (dom : Domain Ω Γ) (K S A B : ℝ) :=
  4*K*(A + factor dom * 2)*(B + lengthFactor S * 2)

theorem budget_nonneg (dom : Domain Ω Γ) (hk : 0 ≤ K) (S : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ budget dom K S A B := by
  have hl := ladyConstant_nonneg
  have hf := factor_nonneg dom
  unfold budget lengthFactor
  positivity

theorem nonlinear_cost (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (ha : 0 ≤ A) (hu : Bounded dom S A P) (hp : Mixed S B P)
    (hz : Bounded dom S (factor dom * 2) z) (hm : Mixed S (lengthFactor S * 2) z) :
    Cost S (nonlinear dom P z) (budget dom K S A B) := by
  have hf : 0 ≤ factor dom * 2 := mul_nonneg (factor_nonneg _) (by norm_num)
  have h₁ : Cost S (load dom P P) _ := load_estimate dom l ha hu hp
  have h₂ : Cost S (load dom P z) _ := load_estimate dom l ha hu hm
  have h₃ : Cost S (load dom z P) _ := load_estimate dom l hf hz hp
  have h₄ : Cost S (load dom z z) _ := load_estimate dom l hf hz hm
  exact ((h₁.add h₂).add (h₃.add h₄)).mono (by unfold budget; exact le_of_eq (by ring))

theorem rhs_cost (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (ha : 0 ≤ A) (hu : Bounded dom S A P) (hp : Mixed S B P)
    (hz : Bounded dom S (factor dom * 2) z) (hm : Mixed S (lengthFactor S * 2) z)
    (hf : MemLp F 2 τ) : Cost S (rhs dom P z F) (2*(budget dom K S A B + work S F)) := by
  apply (nonlinear_cost dom l ha hu hp hz hm).add
  exact ⟨(turnField Ω).comp_memLp' hf,by simp only [work,turnField_norm,le_refl]⟩

theorem rhs_difference (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hp : Mixed S B P) (hz : Mixed S M z) (hw : Mixed S R w) :
    rhs dom P z F - rhs dom P w F =ᵐ[τ]
      (load dom (z-w) P + load dom (z-w) z) + (load dom P (z-w) + load dom w (z-w)) := by
  filter_upwards [load_sub_left (z := z) (P := w) dom l hp,
    load_sub_left (z := z) (P := w) dom l hz,load_sub_right (z := P) dom l hz hw,
    load_sub_right (z := w) dom l hz hw] with t h₁ h₂ h₃ h₄
  simp only [rhs,nonlinear,Pi.sub_apply,Pi.add_apply] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁,h₂,h₃,h₄]
  abel

theorem difference_cost (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hu : Bounded dom S A P) (hp : Mixed S B P)
    (hw : Bounded dom S (factor dom * 2) w) (hw' : Mixed S (lengthFactor S * 2) w)
    (hz : Mixed S (lengthFactor S * 2) z)
    (hd : Bounded dom S (factor dom * R) (z-w)) (hd' : Mixed S (lengthFactor S * R) (z-w)) :
    Cost S (rhs dom P z F - rhs dom P w F) (budget dom K S A B * R) := by
  have hf := factor_nonneg dom
  have hm : 0 ≤ factor dom * R := mul_nonneg hf hr
  have h₁ : Cost S (load dom (z-w) P) _ := load_estimate dom l hm hd hp
  have h₂ : Cost S (load dom (z-w) z) _ := load_estimate dom l hm hd hz
  have h₃ : Cost S (load dom P (z-w)) _ := load_estimate dom l ha hu hd'
  have h₄ : Cost S (load dom w (z-w)) _ := load_estimate dom l (by positivity) hw hd'
  refine (((h₁.add h₂).add (h₃.add h₄)).mono ?_).congr (rhs_difference dom l hp hz hw').symm
  have hk := l.nonneg
  have ht : 0 ≤ lengthFactor S := mul_nonneg ladyConstant_nonneg (Real.sqrt_nonneg _)
  unfold budget
  linarith only [show 0 ≤ K*A*B*R by positivity,
    show 0 ≤ K*factor dom*B*R by positivity,show 0 ≤ K*A*lengthFactor S*R by positivity]

end SingleControl.Injection
