module
public import SingleControl.Legs
public import SingleControl.Angular
import Mathlib.Tactic.Ring

/-! # The Hamiltonian of a bracket, with the sign of the four-leg word -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

abbrev one := ((1:ℝ),(0:ℝ))
abbrev two := ((0:ℝ),(1:ℝ))

def poisson (f g : Plane → ℝ) (x : Plane) :=
  fderiv ℝ f x one * fderiv ℝ g x two - fderiv ℝ f x two * fderiv ℝ g x one

variable {f g : Plane → ℝ} {x : Plane}

def H (f : Plane → ℝ) (x v w : Plane) := fderiv ℝ (fderiv ℝ f) x v w

theorem columns (hf : ContDiffAt ℝ 2 f x) (v w : Plane) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = H f x v w := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have he := hd.clm_apply (hasFDerivAt_const (x := x) (c := w))
  simpa [H] using! DFunLike.congr_fun he.fderiv v

theorem column_diff (hf : ContDiffAt ℝ 2 f x) (w : Plane) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const _)

theorem field_deriv (hf : ContDiffAt ℝ 2 f x) (v : Plane) :
    fderiv ℝ (Extension.field f) x v = (-H f x v two,H f x v one) := by
  have h := ((column_diff hf two).hasFDerivAt.neg.prodMk (column_diff hf one).hasFDerivAt)
  change HasFDerivAt (Extension.field f) _ x at h
  rw [h.fderiv]
  simp [columns hf,one,two]

theorem poisson_deriv (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : Plane) :
    fderiv ℝ (poisson f g) x v =
      H g x (Extension.field f x) v - H f x (Extension.field g x) v := by
  have hp := (((column_diff hf one).hasFDerivAt.mul (column_diff hg two).hasFDerivAt).sub
    ((column_diff hf two).hasFDerivAt.mul (column_diff hg one).hasFDerivAt))
  have hs : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have ht : IsSymmSndFDerivAt ℝ g x := hg.isSymmSndFDerivAt (by simp)
  change HasFDerivAt (poisson f g) _ x at hp
  rw [hp.fderiv,H,H,ht (Extension.field f x) v,hs (Extension.field g x) v,
    Hamilton.linear _ (Extension.field f x),Hamilton.linear _ (Extension.field g x)]
  simp [columns hf,columns hg,Extension.field,H,one,two]
  ring

theorem poisson_field (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    commutator (Extension.field f) (Extension.field g) x =
      Extension.field (poisson f g) x := by
  rw [commutator,field_deriv hg,field_deriv hf]
  change _ = (-fderiv ℝ (poisson f g) x two,fderiv ℝ (poisson f g) x one)
  rw [poisson_deriv hf hg,poisson_deriv hf hg]
  ext <;> simp [one,two]
  ring

end SingleControl.Bracket
