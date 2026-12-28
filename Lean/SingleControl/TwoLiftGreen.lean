module
public import SingleControl.TwoLiftMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Green identity for the sum of two independent smooth wall profiles -/
@[expose] public noncomputable section
namespace SingleControl.TwoLift
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {h : Domain Ω Γ}
  {T : ℝ} {Y : H Ω} {x : Scalar Ω} {F G P J D : ℝ → H Ω}
  {α a b : ℝ → ℝ} {W Z : ℝ → Scalar Ω} {z₀ z₁ : Scalar Ω} {D₀ D₁ : H Ω}
  {ζ₀ ζ₁ : Plane → ℝ} {g : Signals c T}


theorem green (h : Domain Ω Γ) (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁)
    {q : BoundaryData c} {r s : ℝ}
    (hq : ⇑q =ᵐ[Cone.Inlet.ds c] fun y => r * ζ₀ (c.ξ y) + s * ζ₁ (c.ξ y)) :
    WallGreen c (r • read h h₀.continuous + s • read h h₁.continuous)
      (r • read h (smooth_gradient h₀).continuous + s • read h (smooth_gradient h₁).continuous)
      q := by
  let ζ := fun y => r * ζ₀ y + s * ζ₁ y
  have hs : ContDiff ℝ ∞ ζ := (contDiff_const.mul h₀).add (contDiff_const.mul h₁)
  have hw : OnWall c ζ := by
    intro y hy hn
    simp only [ζ,ho y hy hn,hu y hy hn,mul_zero,add_zero]
  have hz : r • read h h₀.continuous + s • read h h₁.continuous =
      read h hs.continuous := by
    apply Lp.ext
    filter_upwards [read_ae h hs.continuous,Lp.coeFn_add (r • read h h₀.continuous)
      (s • read h h₁.continuous),Lp.coeFn_smul r (read h h₀.continuous),
      Lp.coeFn_smul s (read h h₁.continuous),read_ae h h₀.continuous,read_ae h h₁.continuous]
      with y h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₅,h₆,h₁]
    rfl
  have hg : r • read h (smooth_gradient h₀).continuous +
      s • read h (smooth_gradient h₁).continuous =
      read h (smooth_gradient hs).continuous := by
    apply Lp.ext
    filter_upwards [read_ae h (smooth_gradient hs).continuous,
      Lp.coeFn_add (r • read h (smooth_gradient h₀).continuous)
        (s • read h (smooth_gradient h₁).continuous),
      Lp.coeFn_smul r (read h (smooth_gradient h₀).continuous),
      Lp.coeFn_smul s (read h (smooth_gradient h₁).continuous),
      read_ae h (smooth_gradient h₀).continuous,read_ae h (smooth_gradient h₁).continuous]
      with y h₁' h₂ h₃ h₄ h₅ h₆
    rw [h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₅,h₆,h₁']
    have he := (((h₀.differentiable (by simp) y).hasFDerivAt.const_mul r).add
      ((h₁.differentiable (by simp) y).hasFDerivAt.const_mul s)).fderiv
    change r • gradMap (fderiv ℝ ζ₀ y) + s • gradMap (fderiv ℝ ζ₁ y) = gradMap (fderiv ℝ ζ y)
    rw [show fderiv ℝ ζ y = _ from he,map_add,map_smul,map_smul]
  rw [hz,hg]
  exact smooth_green h hs hw hq

theorem Motion.strong (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁) (hg : PairTrace c ζ₀ ζ₁ a b g)
    (u : Motion h Y T x F α a b (read h h₀.continuous) (read h h₁.continuous)
      (read h (smooth_gradient h₀).continuous) (read h (smooth_gradient h₁).continuous) W G P) :
    StrongFlux h 1 (fun t => α t • Y) F g W G := by
  refine ⟨u.continuous,u.diff,?_,P,u.advects,?_,?_⟩
  · filter_upwards [hg,u.graph] with t ht hr
    rw [sub_sub,sub_sub] at hr
    exact (green h h₀ h₁ ho hu ht).change hr
  · simpa only [one_smul] using u.square
  · simpa only [one_smul] using u.equation

end SingleControl.TwoLift
