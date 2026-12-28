module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Convection
public import Planar.InteriorProof.WallFluxDef

/-!
# Rigid tests and the divergence identity for rigid tests

One flux combines both integrations by parts. The cancellation uses
only the trace and antisymmetric part of the velocity derivative.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

namespace Four

def rigid (p : Four) (x : Plane) : Plane :=
  (-(p.second + 2 * p.radial * x.2), p.first + 2 * p.radial * x.1)

theorem smooth_eval (p : Four) : ContDiff ℝ ∞ p.eval := by
  unfold Four.eval Profile.sq
  fun_prop

theorem rigid_smooth (p : Four) : ContDiff ℝ ∞ p.rigid := by
  unfold rigid
  fun_prop

theorem derivative (p : Four) (x y : Plane) :
    fderiv ℝ p.eval x y = (p.rigid x).2 * y.1 - (p.rigid x).1 * y.2 := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have h : HasFDerivAt p.eval _ x :=
    (((hx.const_mul p.first).const_add p.constant).add (hy.const_mul p.second)).add
      (((hx.pow 2).add (hy.pow 2)).const_mul p.radial)
  rw [h.fderiv]
  simp [rigid]
  ring

theorem rigid_derivative (p : Four) (x y : Plane) :
    fderiv ℝ p.rigid x y = (-(2*p.radial*y.2), 2*p.radial*y.1) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have h : HasFDerivAt p.rigid _ x :=
    (((hy.const_mul (2*p.radial)).const_add p.second).neg).prodMk
      ((hx.const_mul (2*p.radial)).const_add p.first)
  rw [h.fderiv]
  simp

end Four

namespace Tests

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ} (u : tests dom D)

theorem differential (x : Plane) (hx : x ∈ Ω) :
    Green.div (field u) x = 0 ∧
    (fderiv ℝ (field u) x (1,0)).2 - (fderiv ℝ (field u) x (0,1)).1 = ζ u x := by
  have h := ((smooth u).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he : fderiv ℝ (field u) x = _ :=
    ((h.hasFDerivAt.clm_apply (hasFDerivAt_const (0,1) x)).neg.prodMk
      (h.hasFDerivAt.clm_apply (hasFDerivAt_const (1,0) x))).fderiv
  have hs := ((smooth u).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (1,0) (0,1)
  simp [Green.div, he, hs, laplacian u x hx]

def flux (p : Four) (x : Plane) : Plane :=
  (2 * p.eval x * ζ u x - 2 * ((field u x).1 * (p.rigid x).1 +
    (field u x).2 * (p.rigid x).2)) • field u x +
    Profile.sq (field u x) • p.rigid x

theorem flux_smooth (p : Four) : ContDiff ℝ ∞ (flux u p) := by
  have h := field_smooth u
  have hp := p.rigid_smooth
  have hg := (represents u).1
  have hq := p.smooth_eval
  exact (((((contDiff_const (c := (2:ℝ))).mul hq).mul hg).sub ((contDiff_const (c := (2:ℝ))).mul ((h.fst.mul hp.fst).add
    (h.snd.mul hp.snd)))).smul h).add
      (((h.fst.pow 2).add (h.snd.pow 2)).smul hp)

set_option maxHeartbeats 700000 in
theorem flux_div (p : Four) (x : Plane) (hx : x ∈ Ω) :
    Green.div (flux u p) x = 2 * (p.eval x * advect u u x) := by
  have hv := ((field_smooth u).differentiable (by simp) x).hasFDerivAt
  have hr := (p.rigid_smooth.differentiable (by simp) x).hasFDerivAt
  have hz := ((represents u).1.differentiable (by simp) x).hasFDerivAt
  have hp := (p.smooth_eval.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (flux u p) _ x :=
    (((hp.const_mul 2).mul hz |>.sub
      (((hv.fst.mul hr.fst).add (hv.snd.mul hr.snd)).const_mul 2)).smul hv).add
      (((hv.fst.pow 2).add (hv.snd.pow 2)).smul hr)
  obtain ⟨hdiv,hcurl⟩ := differential u x hx
  unfold Green.div at hdiv ⊢
  rw [h.fderiv, advect, FlowAnalysis.PhysicalStress.clm_apply_coordinates
    (fderiv ℝ (ζ u) x) (field u x)]
  simp [Four.derivative, Four.rigid_derivative]
  rw [show (fderiv ℝ (field u) x (0,1)).2 = -(fderiv ℝ (field u) x (1,0)).1
    from eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hdiv), ← hcurl]
  ring

end Tests
end Planar.Interior
