module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TwoDisk.Bounded
public import Planar.InteriorProof.Green

/-! # Conserved integrals and the angular obstruction -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

open WallEvolution
local notation "μ" => volume.restrict Ω
variable {o : Plane} {R c r : ℝ} {p : Four}

variable {f g : Plane → ℝ}

theorem differential (hf : ContDiff ℝ ∞ f) (x : Plane) (hl : planarLap f x = g x) :
    Green.div (Extension.field f) x = 0 ∧
    (fderiv ℝ (Extension.field f) x (1,0)).2 - (fderiv ℝ (Extension.field f) x (0,1)).1 = g x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he : fderiv ℝ (Extension.field f) x = _ :=
    ((h.hasFDerivAt.clm_apply (hasFDerivAt_const (0,1) x)).neg.prodMk
      (h.hasFDerivAt.clm_apply (hasFDerivAt_const (1,0) x))).fderiv
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (1,0) (0,1)
  unfold planarLap at hl
  simp [Green.div, he, hs, hl]

def flux (f g : Plane → ℝ) (p : Four) (x : Plane) : Plane :=
  (2 * p.eval x * g x - 2 * ((Extension.field f x).1 * (p.rigid x).1 +
    (Extension.field f x).2 * (p.rigid x).2)) • Extension.field f x +
    Profile.sq (Extension.field f x) • p.rigid x

theorem flux_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Four) : ContDiff ℝ ∞ (flux f g p) := by
  have h := Extension.field_smooth hf
  have hp := p.rigid_smooth
  have hq := p.smooth_eval
  exact (((((contDiff_const (c := (2:ℝ))).mul hq).mul hg).sub ((contDiff_const (c := (2:ℝ))).mul ((h.fst.mul hp.fst).add
    (h.snd.mul hp.snd)))).smul h).add
      (((h.fst.pow 2).add (h.snd.pow 2)).smul hp)

set_option maxHeartbeats 700000 in
theorem flux_div (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Four) (x : Plane)
    (hl : planarLap f x = g x) :
    Green.div (flux f g p) x = 2 * (p.eval x * fderiv ℝ g x (Extension.field f x)) := by
  have hv := ((Extension.field_smooth hf).differentiable (by simp) x).hasFDerivAt
  have hr := (p.rigid_smooth.differentiable (by simp) x).hasFDerivAt
  have hz := (hg.differentiable (by simp) x).hasFDerivAt
  have hp := (p.smooth_eval.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (flux f g p) _ x :=
    (((hp.const_mul 2).mul hz |>.sub
      (((hv.fst.mul hr.fst).add (hv.snd.mul hr.snd)).const_mul 2)).smul hv).add
      (((hv.fst.pow 2).add (hv.snd.pow 2)).smul hr)
  obtain ⟨hdiv,hcurl⟩ := differential hf x hl
  unfold Green.div at hdiv ⊢
  rw [h.fderiv, FlowAnalysis.PhysicalStress.clm_apply_coordinates
    (fderiv ℝ g x) (Extension.field f x)]
  simp [Four.derivative, Four.rigid_derivative]
  rw [show (fderiv ℝ (Extension.field f) x (0,1)).2 = -(fderiv ℝ (Extension.field f) x (1,0)).1
    from eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hdiv), ← hcurl]
  ring

theorem stream_area (G : WallGeometry Ω) (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (hz : ∀ x ∈ frontier Ω, f x = c) (t : ℝ) :
    Transit.area (Extension.field f (G.γ t)) (deriv G.γ t) = 0 := by
  have he : f ∘ G.γ = fun _ => c := funext fun s => hz _ (G.onWall s)
  have hh := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (G.regular.differentiable (by simp) t).hasDerivAt).deriv
  rw [he,deriv_const] at hh
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at hh
  simp only [smul_eq_mul] at hh
  unfold Transit.area Extension.field
  dsimp
  linarith

theorem flux_area (G : WallGeometry Ω) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x ∈ frontier Ω, f x = 0) (hc : ∀ x ∈ frontier Ω, p.eval x = c)
    (t : WallParameter) :
    Transit.area (flux f g p (G.γ t.val)) (deriv G.γ t.val) = 0 := by
  have he : p.rigid = Extension.field p.eval := by
    funext x
    simp [Extension.field,Four.derivative,Four.rigid]
  have ha (a b : ℝ) (x y z : Plane) :
      Transit.area (a • x + b • y) z = a * Transit.area x z + b * Transit.area y z := by
    simp [Transit.area]
    ring
  rw [flux,ha,stream_area G hf 0 hz,he,stream_area G p.smooth_eval c hc,mul_zero,mul_zero,add_zero]

end Planar.Interior.AngularExample
