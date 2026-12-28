module
public import SingleControl.FlowClock
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Module

/-! # Second derivatives of an autonomous flow at time zero -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)

def joint (p : ℝ × Plane) : Plane := g.Φ p.1 p.2

theorem time (p : ℝ × Plane) :
    fderiv ℝ (joint g) p (1,0) = g.Z (joint g p) := by
  obtain ⟨t,x⟩ := p
  have ht := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hf := (g.joint.differentiable (by simp) (t,x)).hasFDerivAt
  have hd := hf.comp_hasDerivAt t ht
  exact hd.unique (g.curve x t)

theorem space (x v : Plane) :
    fderiv ℝ (joint g) (0,x) (0,v) = v := by
  have hf := (g.joint.differentiable (by simp) (0,x)).hasFDerivAt
  have hp := (hasFDerivAt_const (0:ℝ) x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hd := hf.comp x hp
  have he : HasFDerivAt (fun x => g.Φ 0 x)
      (ContinuousLinearMap.id ℝ Plane) x := by
    simpa only [g.identity] using! (hasFDerivAt_id (𝕜 := ℝ) x)
  exact DFunLike.congr_fun (hd.unique he) v

theorem split (s : ℝ) (v : Plane) :
    (s,v) = s • ((1:ℝ),(0:Plane)) + (0,v) := by simp

theorem differential (x v : Plane) (s : ℝ) :
    fderiv ℝ (joint g) (0,x) (s,v) = s • g.Z x + v := by
  rw [split s v,map_add,map_smul,time,space,joint,g.identity]

theorem time_hessian (x v : Plane) (s : ℝ) :
    fderiv ℝ (fderiv ℝ (joint g)) (0,x) (s,v) (1,0) =
      fderiv ℝ g.Z x (s • g.Z x + v) := by
  have hd := ((g.joint.fderiv_right (m := (1:ℕ)) (by simp)).differentiable
    (by simp) (0,x)).hasFDerivAt
  have h₁ := hd.clm_apply (hasFDerivAt_const (x := ((0:ℝ),x)) (c := ((1:ℝ),(0:Plane))))
  have h₂ := ((g.smooth.differentiable (by simp) (joint g (0,x))).hasFDerivAt).comp
    (0,x) (g.joint.differentiable (by simp) (0,x)).hasFDerivAt
  have he : (fun p => fderiv ℝ (joint g) p (1,0)) = g.Z ∘ joint g := funext (time g)
  unfold joint at he
  rw [he] at h₁
  have hh := DFunLike.congr_fun (h₁.unique h₂) (s,v)
  simpa [joint,g.identity, show s • g.Z x + v =
    fderiv ℝ (joint g) (0,x) (s,v) from (differential g x v s).symm] using! hh

theorem space_hessian (x v u : Plane) (s : ℝ) :
    fderiv ℝ (fderiv ℝ (joint g)) (0,x) (0,v) (s,u) =
      s • fderiv ℝ g.Z x v := by
  have hd := ((g.joint.fderiv_right (m := (1:ℕ)) (by simp)).differentiable
    (by simp) (0,x)).hasFDerivAt
  have hp := (hasFDerivAt_const (0:ℝ) x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have h₁ := (hd.comp x hp).clm_apply (hasFDerivAt_const (x := x) (c := (s,u)))
  have h₂ := (((g.smooth.differentiable (by simp) x).hasFDerivAt).const_smul s).add_const u
  have he : (fun y => fderiv ℝ (joint g) (0,y) (s,u)) =
      fun y => s • g.Z y + u := funext fun y => differential g y u s
  unfold joint at he
  simp only [Function.comp_def] at h₁
  rw [he] at h₁
  simpa using! DFunLike.congr_fun (h₁.unique h₂) v

theorem diagonal (x v : Plane) (s : ℝ) :
    fderiv ℝ (fderiv ℝ (joint g)) (0,x) (s,v) (s,v) =
      s • fderiv ℝ g.Z x (s • g.Z x + v) + s • fderiv ℝ g.Z x v := by
  have hs : IsSymmSndFDerivAt ℝ (joint g) (0,x) :=
    g.joint.contDiffAt.isSymmSndFDerivAt (by simp)
  nth_rw 1 [split s v]
  rw [map_add,map_smul,add_apply,smul_apply,
    hs (1,0) (s,v),time_hessian,space_hessian]

end SingleControl.Bracket
