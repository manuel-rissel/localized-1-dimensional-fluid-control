module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Normalized second primitives of finite angular series -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket
open scoped ContDiff

inductive Trig : (ℝ → ℝ) → Prop
  | basic (n : ℤ) (a b : ℝ) :
      Trig (fun x => a * Real.cos ((n : ℝ) * x) + b * Real.sin ((n : ℝ) * x))
  | add {g h : ℝ → ℝ} : Trig g → Trig h → Trig (g + h)

variable {g : ℝ → ℝ}

theorem Trig.smooth (h : Trig g) : ContDiff ℝ ∞ g := by
  induction h with
  | basic => fun_prop
  | add _ _ ih ik => exact ih.add ik

theorem Trig.periodic (h : Trig g) : Function.Periodic g (2 * Real.pi) := by
  induction h with
  | basic n a b =>
    intro x
    dsimp only
    rw [mul_add, Real.cos_periodic.int_mul n, Real.sin_periodic.int_mul n]
  | add _ _ ih ik => exact ih.add ik

theorem Trig.const (a : ℝ) : Trig (fun _ => a) := by
  simpa using Trig.basic 0 a 0

theorem trig_deriv (n : ℤ) (a b : ℝ) :
    deriv (fun x => a * Real.cos ((n : ℝ)*x) + b * Real.sin ((n : ℝ)*x)) =
    fun x => b*n * Real.cos ((n : ℝ)*x) + -(a*n) * Real.sin ((n : ℝ)*x) := by
  funext x
  have hx := (hasDerivAt_id' x).const_mul (n : ℝ)
  have h := (hx.cos.const_mul a).fun_add (hx.sin.const_mul b)
  apply (h.congr_deriv ?_).deriv
  ring

/-- Remove the constant mode and take the unique periodic second primitive
vanishing at zero. The residual constant will be controlled by Rolle's theorem. -/
theorem Trig.twice (h : Trig g) :
    ∃ p : ℝ → ℝ, ∃ c : ℝ, Trig p ∧ p 0 = 0 ∧ ∀ x, deriv (deriv p) x = g x - c := by
  induction h with
  | basic n a b =>
    by_cases hn : n = 0
    · subst n
      exact ⟨_,a,Trig.const 0,rfl,fun x => by simp⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    let A : ℝ := -a / n^2
    let B : ℝ := -b / n^2
    refine ⟨_,0,(Trig.basic n A B).add (Trig.const (-A)),by simp,fun x => ?_⟩
    change deriv (deriv (fun x => (A * Real.cos ((n : ℝ)*x) + B * Real.sin ((n : ℝ)*x))
      + -A)) x = _
    rw [deriv_add_const',trig_deriv,trig_deriv]
    unfold A B
    field_simp
    ring
  | add _ _ ih ik =>
    obtain ⟨p,c,hp,hp₀,ep⟩ := ih
    obtain ⟨q,d,hq,hq₀,eq⟩ := ik
    refine ⟨_,c+d,hp.add hq,by simp [hp₀,hq₀],fun x => ?_⟩
    obtain ⟨dp,sp⟩ := contDiff_infty_iff_deriv.mp hp.smooth
    obtain ⟨dq,sq⟩ := contDiff_infty_iff_deriv.mp hq.smooth
    have hd : deriv (p+q) = deriv p + deriv q := funext fun u => deriv_add (dp u) (dq u)
    rw [hd,deriv_add (sp.differentiable (by simp) x) (sq.differentiable (by simp) x),
      ep,eq,Pi.add_apply]
    ring

end SingleControl.WavePacket
