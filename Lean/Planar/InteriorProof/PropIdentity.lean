module

public import Planar.InteriorProof.PropLocal
public import Boundary.SmoothCutoff

/-!
# The two localized interactions in the four moments lemma

The derivative operators act on smooth functions on the plane. Each
interaction uses a smooth cutoff of a linear function near the support
of the original test. Only the linear germ is relevant to its value.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior.Moments
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

def part (v : Plane) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x v

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

def lap (f : Plane → ℝ) := part e₁ (part e₁ f) + part e₂ (part e₂ f)

/-- The symmetric vorticity interaction
J∇f · ∇Δg + J∇g · ∇Δf in the proof of Lemma 6.1. -/
def bracket (f g : Plane → ℝ) (x : Plane) : ℝ :=
  part e₁ f x * part e₂ (lap g) x - part e₂ f x * part e₁ (lap g) x +
  part e₁ g x * part e₂ (lap f) x - part e₂ g x * part e₁ (lap f) x

def lin (a b : ℝ) (x : Plane) := a*x.1 + b*x.2

variable {f g : Plane → ℝ}

theorem part_smooth (v : Plane) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (part v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem lap_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  (part_smooth _ (part_smooth _ hf)).add (part_smooth _ (part_smooth _ hf))

theorem lin_smooth (a b : ℝ) : ContDiff ℝ ∞ (lin a b) := by
  unfold lin
  fun_prop

theorem part_lin (v : Plane) (a b : ℝ) :
    part v (lin a b) = fun _ => a*v.1 + b*v.2 := by
  funext x
  have h : HasFDerivAt (lin a b) _ x :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul a).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul b)
  simp [part,h.fderiv]

theorem part_const (v : Plane) (c : ℝ) : part v (fun _ => c) = 0 := by
  funext x
  simp [part]

theorem part_add (v : Plane) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    part v (f+g) = part v f + part v g := by
  funext x
  unfold part
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem part_mul (v : Plane) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    part v (f*g) = f * part v g + g * part v f := by
  funext x
  unfold part
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem lap_lin (a b : ℝ) : lap (lin a b) = 0 := by
  simp only [lap,part_lin,part_const,add_zero]

private theorem cmul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (f*g) := hf.mul hg

private theorem cadd (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (f+g) := hf.add hg

theorem lap_mul_lin (a b : ℝ) (hf : ContDiff ℝ ∞ f) :
    lap (lin a b * f) = lin a b * lap f +
      ((fun _ => 2*a) * part e₁ f + (fun _ => 2*b) * part e₂ f) := by
  have hl := lin_smooth a b
  unfold lap
  rw [part_mul e₁ hl hf,part_mul e₂ hl hf,
      part_add e₁ (cmul hl (part_smooth e₁ hf)) (cmul hf (part_smooth e₁ hl)),
      part_add e₂ (cmul hl (part_smooth e₂ hf)) (cmul hf (part_smooth e₂ hl)),
      part_mul e₁ hl (part_smooth e₁ hf),part_mul e₁ hf (part_smooth e₁ hl),
      part_mul e₂ hl (part_smooth e₂ hf),part_mul e₂ hf (part_smooth e₂ hl)]
  funext x
  simp [part_lin,part_const]
  ring

theorem lap_square (a b : ℝ) :
    lap (lin a b * lin a b) = fun _ => 2*a^2 + 2*b^2 := by
  rw [lap_mul_lin a b (lin_smooth a b),lap_lin]
  funext x
  simp [part_lin]
  ring

theorem part_lap_mul_lin (v : Plane) (a b : ℝ) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    part v (lap (lin a b * f)) x =
      lin a b x * part v (lap f) x + lap f x * (a*v.1+b*v.2) +
        2*a * part v (part e₁ f) x + 2*b * part v (part e₂ f) x := by
  have hl := lin_smooth a b
  have h₁ := cmul (contDiff_const (c := 2*a)) (part_smooth e₁ hf)
  have h₂ := cmul (contDiff_const (c := 2*b)) (part_smooth e₂ hf)
  rw [lap_mul_lin a b hf,part_add v (cmul hl (lap_smooth hf)) (cadd h₁ h₂),
    part_mul v hl (lap_smooth hf),part_add v h₁ h₂,
    part_mul v (contDiff_const (c := 2*a)) (part_smooth e₁ hf),
    part_mul v (contDiff_const (c := 2*b)) (part_smooth e₂ hf)]
  simp [part_lin,part_const,add_assoc]

theorem part_comm (u v : Plane) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    part u (part v f) x = part v (part u f) x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hp (w : Plane) : fderiv ℝ (part w f) x = _ :=
    (h.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u v
  simp [part,hp,hs]

theorem linear_identity (a b : ℝ) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    bracket (lin a b * f) (lin a b) x - (1/2 : ℝ) * bracket f (lin a b * lin a b) x =
      2 * (a^2-b^2) * part e₂ (part e₁ f) x -
      2*a*b * (part e₁ (part e₁ f) x - part e₂ (part e₂ f) x) := by
  unfold bracket
  rw [lap_lin, lap_square, part_lap_mul_lin e₁ a b hf, part_lap_mul_lin e₂ a b hf,
    part_mul e₁ (lin_smooth a b) (lin_smooth a b),
    part_mul e₂ (lin_smooth a b) (lin_smooth a b),part_comm e₁ e₂ hf]
  have hz (v : Plane) : part v 0 = 0 := part_const v 0
  simp [part_lin,part_const,hz]
  ring

end Planar.Interior.Moments
