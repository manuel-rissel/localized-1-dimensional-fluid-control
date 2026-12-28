module
public import SingleControl.Realize
public import SingleControl.ChartVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Approximate generation is linear on the closed physical region -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial Set

variable {U W : Set Plane} {A : Fields} {ho : IsOpen U} {V Z : Plane → Plane}

theorem ApproximatesOn.of_mem (h : V ∈ generated A U ho) : ApproximatesOn A U ho W V :=
  fun _ _ _ _ hd => ⟨V,h,fun _ _ => by simpa using hd.le⟩

theorem ApproximatesOn.congr (h : ApproximatesOn A U ho W V) (he : EqOn V Z (U ∩ W)) :
    ApproximatesOn A U ho W Z := by
  intro D hc hi ε heps
  obtain ⟨f,hf,ha⟩ := h D hc hi ε heps
  exact ⟨f,hf,fun x hx => by rw [← he (hi hx)]; exact ha x hx⟩

theorem ApproximatesOn.add (h : ApproximatesOn A U ho W V) (k : ApproximatesOn A U ho W Z) :
    ApproximatesOn A U ho W (V + Z) := by
  intro D hc hi ε he
  obtain ⟨f,hf,h₁⟩ := h D hc hi (ε/2) (half_pos he)
  obtain ⟨g,hg,h₂⟩ := k D hc hi (ε/2) (half_pos he)
  refine ⟨f+g,(generated A U ho).add_mem hf hg,fun x hx => ?_⟩
  exact (dist_add_add_le _ _ _ _).trans ((add_le_add (h₁ x hx) (h₂ x hx)).trans_eq
    (add_halves ε))

theorem ApproximatesOn.smul (h : ApproximatesOn A U ho W V) (c : ℝ) :
    ApproximatesOn A U ho W (c • V) := by
  intro D hc hi ε he
  obtain ⟨f,hf,ha⟩ := h D hc hi (ε / (|c|+1)) (by positivity)
  refine ⟨c • f,(generated A U ho).smul_mem c hf,fun x hx => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,← dist_eq_norm]
  exact (mul_le_mul (show |c| ≤ |c| + 1 by linarith) (ha x hx) dist_nonneg
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))

def streams (A : Fields) (U : Set Plane) (ho : IsOpen U) (W : Set Plane) :
    Submodule ℝ (↥(U ∩ W) → ℝ) where
  carrier := {f | ∃ p : Plane → ℝ, (∀ x : ↥(U ∩ W), f x = p x) ∧
    (∀ x ∈ U ∩ W, DifferentiableAt ℝ p x) ∧ ApproximatesOn A U ho W (Extension.field p)}
  zero_mem' := by
    refine ⟨fun _ => 0, fun _ => rfl, fun _ _ => differentiableAt_const _, ?_⟩
    apply (ApproximatesOn.of_mem ((generated A U ho).zero_mem) (W := W)).congr
    intro x _
    simp [Extension.field]
    rfl
  add_mem' := by
    rintro f g ⟨p,hp,hd,ha⟩ ⟨q,hq,he,hb⟩
    refine ⟨p+q,fun x => congrArg₂ (· + ·) (hp x) (hq x),
      fun x hx => (hd x hx).add (he x hx), (ha.add hb).congr ?_⟩
    intro x hx
    simp [Extension.field,fderiv_add (hd x hx) (he x hx),add_comm,Prod.mk_add_mk]
  smul_mem' := by
    rintro c f ⟨p,hp,hd,ha⟩
    refine ⟨c • p,fun x => congrArg (c • ·) (hp x),
      fun x hx => (hd x hx).const_smul c, (ha.smul c).congr ?_⟩
    intro x hx
    simp [Extension.field,fderiv_const_smul (hd x hx),Prod.smul_mk]

end SingleControl.Bracket
