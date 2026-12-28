module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Polynomial approximation with two derivatives on the unit interval -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.UnitDepth
open Set
open scoped ContDiff

/-- Real polynomial functions with induction directly on the monomial sum. -/
inductive Poly : (ℝ → ℝ) → Prop
  | basic (a : ℝ) (m : ℕ) : Poly (fun y => a * y ^ m)
  | add {p q : ℝ → ℝ} : Poly p → Poly q → Poly (p + q)

variable {p f : ℝ → ℝ} {δ : ℝ}

theorem Poly.const (a : ℝ) : Poly (fun _ => a) := by
  simpa only [pow_zero,mul_one] using Poly.basic a 0

theorem Poly.smooth (hp : Poly p) : ContDiff ℝ ∞ p := by
  induction hp with
  | basic => fun_prop
  | add _ _ ih ik => exact ih.add ik

theorem uniform (hf : Continuous f) (hδ : 0 < δ) :
    ∃ p, Poly p ∧ ∀ y ∈ Icc (0:ℝ) 1, |f y - p y| ≤ δ := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hδ
  refine ⟨fun y => p.eval y,?_,fun y hy => by rw [abs_sub_comm]; exact (hp y hy).le⟩
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    simp only [Polynomial.eval_add]
    exact .add ih ik
  | monomial i a =>
    simp only [Polynomial.eval_monomial]
    exact .basic a i

theorem Poly.integrate (hp : Poly p) :
    ∃ q, Poly q ∧ q 0 = 0 ∧ ∀ y, HasDerivAt q (p y) y := by
  induction hp with
  | basic a i =>
    refine ⟨_,.basic (a / ((i:ℝ)+1)) (i+1), by simp,fun y => ?_⟩
    refine (((hasDerivAt_id' y).pow (i+1)).const_mul (a / ((i:ℝ)+1))).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
    field_simp
  | add _ _ ih ik =>
    obtain ⟨u,hu,zu,du⟩ := ih
    obtain ⟨v,hv,zv,dv⟩ := ik
    exact ⟨_,hu.add hv,by simp [zu,zv],fun y => (du y).add (dv y)⟩

theorem Poly.integrateFrom (hp : Poly p) (a : ℝ) :
    ∃ q, Poly q ∧ q 0 = a ∧ deriv q = p := by
  obtain ⟨u,hu,zu,du⟩ := hp.integrate
  exact ⟨_,hu.add (.const a), by simp [zu], funext fun y => ((du y).add_const a).deriv⟩

theorem from_derivative (hf : Differentiable ℝ f) (h0 : f 0 = 0)
    (hδ : 0 < δ) (h : ∀ y ∈ Icc (0:ℝ) 1, |deriv f y| ≤ δ) :
    ∀ y ∈ Icc (0:ℝ) 1, |f y| ≤ δ := by
  intro y hy
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (deriv f t) (Icc 0 1) t :=
    fun t _ => (hf t).hasDerivAt.hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0:ℝ) 1, ‖deriv f t‖ ≤ δ := fun t ht => by
    rw [Real.norm_eq_abs]
    exact h t (Ico_subset_Icc_self ht)
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hd hb y hy
  rw [Real.norm_eq_abs,h0,sub_zero,sub_zero] at H
  exact H.trans (mul_le_of_le_one_right hδ.le hy.2)

/-- Interpolate value and slope at zero, and approximate both together with
the second derivative everywhere on the closed unit interval. -/
theorem two_jets (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ) :
    ∃ p, Poly p ∧ p 0 = f 0 ∧ deriv p 0 = deriv f 0 ∧
      ∀ y ∈ Icc (0:ℝ) 1, |(f - p) y| ≤ δ ∧ |deriv (f - p) y| ≤ δ ∧
        |deriv (deriv (f - p)) y| ≤ δ := by
  obtain ⟨df,sf⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨ddf,ssf⟩ := contDiff_infty_iff_deriv.mp sf
  obtain ⟨r,hr,er⟩ := uniform ssf.continuous hδ
  obtain ⟨q,hq,q0,eq⟩ := hr.integrateFrom (deriv f 0)
  obtain ⟨p,hp,p0,ep⟩ := hq.integrateFrom (f 0)
  have dp := hp.smooth.differentiable (by simp)
  have dq := hq.smooth.differentiable (by simp)
  have ed : deriv (f - p) = deriv f - q := by
    rw [← ep]
    exact funext fun t => ((df t).hasDerivAt.sub (dp t).hasDerivAt).deriv
  have e₂ : ∀ y ∈ Icc (0:ℝ) 1, |deriv (deriv f - q) y| ≤ δ := by
    intro y hy
    rw [((ddf y).hasDerivAt.sub (dq y).hasDerivAt).deriv,eq]
    exact er y hy
  have e₁ := from_derivative (ddf.sub dq) (by simp [q0]) hδ e₂
  have e₀ := from_derivative (df.sub dp) (by simp [p0]) hδ (by rwa [ed])
  refine ⟨p,hp,p0,by rw [ep,q0],?_⟩
  rw [ed]
  exact fun y hy => ⟨e₀ y hy,e₁ y hy,e₂ y hy⟩

end SingleControl.WavePacket.UnitDepth
