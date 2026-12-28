module
public import SingleControl.Cubic
import Mathlib.Tactic.Module

/-! # Comparing the four legs with one autonomous flow -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open Set LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)

def square (x : Plane) (s : ℝ) := g.Φ (s^2) x

theorem joint_square : ContDiff ℝ ∞ (fun p : ℝ × Plane => square g p.2 p.1) :=
  g.joint.comp ((contDiff_fst.pow 2).prodMk contDiff_snd)

theorem square_jet (x : Plane) : Jet (square g x) x 0 ((2:ℝ) • g.Z x) := by
  have hc : ContDiff ℝ ∞ (square g x) :=
    (joint_square g).comp (contDiff_id.prodMk contDiff_const)
  have he : square g x 0 = x := by simp [square,g.identity]
  have hd (s : ℝ) : HasDerivAt (square g x) ((2*s) • g.Z (square g x s)) s := by
    have ha : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
      simpa using! ((hasDerivAt_id' s).pow 2)
    exact (g.curve x (s^2)).scomp s ha
  refine ⟨hc,he,by simpa using hd 0,?_⟩
  have hv : deriv (square g x) = fun s => (2*s) • g.Z (square g x s) :=
    funext fun s => (hd s).deriv
  rw [hv]
  have hz := (g.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (hd 0)
  have hm := ((hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)).smul hz
  simpa only [Function.comp_def,he,mul_one,mul_zero,zero_smul,zero_add,add_zero] using! hm

theorem target {C : Set Plane} (hc : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ s ∈ Icc (0:ℝ) 1,
      ‖g.Φ (s^2) x - (x + s^2 • g.Z x)‖ ≤ M * s^3 :=
  cubic (joint_square g) (square_jet g) hc

variable {D : Set Plane} {φ : Plane → ℝ} (h : Extension.Flow D φ)

theorem smooth_commutator : ContDiff ℝ ∞ (commutator g.Z h.Z) :=
  ((h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply g.smooth).sub
    ((g.smooth.fderiv_right (m := ∞) (by simp)).clm_apply h.smooth)

end SingleControl.Bracket
