module
public import SingleControl.FlowJet
import Mathlib.Tactic.Module

/-! # The first two derivatives of a composition of flow segments -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

structure Jet (u : ℝ → Plane) (x v a : Plane) : Prop where
  smooth : ContDiff ℝ ∞ u
  value : u 0 = x
  first : HasDerivAt u v 0
  second : HasDerivAt (deriv u) a 0

theorem start (x : Plane) : Jet (fun _ => x) x 0 0 :=
  ⟨contDiff_const,rfl,hasDerivAt_const _ _,by simp; exact hasDerivAt_const _ _⟩

variable {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)

def leg (s : ℝ) (u : ℝ → Plane) (t : ℝ) := g.Φ (s*t) (u t)

theorem step (s : ℝ) {u : ℝ → Plane} {x v a : Plane} (h : Jet u x v a) :
    Jet (leg g s u) x (s • g.Z x + v)
      (s • fderiv ℝ g.Z x (s • g.Z x + v) + s • fderiv ℝ g.Z x v + a) := by
  let c := fun t : ℝ => (s*t,u t)
  have hc : ContDiff ℝ ∞ c := (contDiff_const.mul contDiff_id).prodMk h.smooth
  have he : c 0 = (0,x) := by simp [c,h.value]
  have hd (t) : HasDerivAt c (s,deriv u t) t := by
    simpa [c] using! (((hasDerivAt_id' t).const_mul s).prodMk
      (h.smooth.differentiable (by simp) t).hasDerivAt)
  have hj : ContDiff ℝ ∞ (joint g) := g.joint
  have h₁ (t : ℝ) : HasDerivAt (leg g s u)
      (fderiv ℝ (joint g) (c t) (s,deriv u t)) t := by
    have hf := (hj.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t (hd t)
    exact hf
  refine ⟨hj.comp hc,by simp [leg,h.value,g.identity],?_,?_⟩
  · simpa only [he,h.first.deriv,differential] using h₁ 0
  · have heq : deriv (leg g s u) = fun t => fderiv ℝ (joint g) (c t) (s,deriv u t) :=
      funext fun t => (h₁ t).deriv
    have h₂ := ((hj.fderiv_right (m := (1:ℕ)) (by simp)).differentiable
      (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
    have h₃ := h₂.clm_apply ((hasDerivAt_const (0:ℝ) s).prodMk h.second)
    rw [heq]
    simp only [Function.comp_def,he,h.first.deriv,diagonal,differential,
      zero_smul,zero_add] at h₃
    exact h₃

variable {D : Set Plane} {φ : Plane → ℝ} (h : Extension.Flow D φ)

def word (x : Plane) := leg h (-1) (leg g (-1) (leg h 1 (leg g 1 (fun _ => x))))

def commutator (X Y : Plane → Plane) (x : Plane) :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

theorem orientation (x : Plane) :
    Jet (word g h x) x 0 ((2:ℝ) • commutator g.Z h.Z x) := by
  have H := step h (-1) (step g (-1) (step h 1 (step g 1 (start x))))
  simp only [one_smul,neg_smul,add_zero,map_add,map_neg,map_zero] at H
  unfold word commutator
  convert H using 1 <;> module

end SingleControl.Bracket
