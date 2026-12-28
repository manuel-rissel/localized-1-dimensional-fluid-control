module

public import Planar.WallData.Extension

/-! # Spatial derivatives of continuously parametrized functions -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v : P → Plane → E} {a b : P → Plane → ℝ} {k : Plane → ℝ}
variable {f : P → ℝ → ℝ}

/-- The parameter is only topological. All derivatives in this
definition are spatial. -/
structure Joint (u : P → Plane → E) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (u p)
  continuous : Continuous (fun z : P × Plane => u z.1 z.2)
  first : Continuous (fun z : P × Plane => fderiv ℝ (u z.1) z.2)

theorem Joint.constant {w : Plane → E} (h : ContDiff ℝ ∞ w) :
    Joint (fun _ : P => w) :=
  ⟨fun _ => h,h.continuous.comp continuous_snd,
    (h.continuous_fderiv (by simp)).comp continuous_snd⟩

theorem Joint.add (h : Joint u) (g : Joint v) : Joint (fun p => u p + v p) := by
  refine ⟨fun p => (h.smooth p).add (g.smooth p),h.continuous.add g.continuous,?_⟩
  exact (h.first.add g.first).congr fun z =>
    (fderiv_add ((h.smooth z.1).differentiable (by simp) z.2)
      ((g.smooth z.1).differentiable (by simp) z.2)).symm

theorem Joint.smul (h : Joint a) (g : Joint u) : Joint (fun p => a p • u p) := by
  refine ⟨fun p => (h.smooth p).smul (g.smooth p),h.continuous.smul g.continuous,?_⟩
  have hc := ((ContinuousLinearMap.smulRightL ℝ Plane E).continuous.comp h.first).clm_apply
    g.continuous
  exact ((h.continuous.smul g.first).add hc).congr fun z =>
    (fderiv_smul ((h.smooth z.1).differentiable (by simp) z.2)
      ((g.smooth z.1).differentiable (by simp) z.2)).symm

theorem scalar_chain {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    fderiv ℝ (g ∘ k) = (deriv g ∘ k) • fderiv ℝ k := by
  funext x
  rw [fderiv_comp _ (h.differentiable (by simp) _) (hk.differentiable (by simp) _),
    ((h.differentiable (by simp) _).hasDerivAt.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.ext
  intro y
  simp [mul_comm]

theorem Joint.pull (h : ∀ p, ContDiff ℝ ∞ (f p))
    (h₀ : Continuous (fun z : P × ℝ => f z.1 z.2))
    (h₁ : Continuous (fun z : P × ℝ => deriv (f z.1) z.2))
    (hk : ContDiff ℝ ∞ k) : Joint (fun p => f p ∘ k) := by
  have he := (continuous_fst (X := P)).prodMk (hk.continuous.comp continuous_snd)
  refine ⟨fun p => (h p).comp hk,h₀.comp he,?_⟩
  have hc := (h₁.comp he).smul ((hk.continuous_fderiv (by simp)).comp continuous_snd)
  exact hc.congr fun z => (congrFun (scalar_chain (h z.1) hk) z.2).symm

structure Twice (a : P → Plane → ℝ) : Prop extends Joint a where
  next : Joint (fun p => fderiv ℝ (a p))

theorem Twice.constant (h : ContDiff ℝ ∞ k) : Twice (fun _ : P => k) :=
  ⟨.constant h,.constant (h.fderiv_right (by simp))⟩

theorem Twice.add (h : Twice a) (g : Twice b) : Twice (fun p => a p + b p) := by
  refine ⟨h.toJoint.add g.toJoint,?_⟩
  have hd (p) : fderiv ℝ (a p + b p) = fderiv ℝ (a p) + fderiv ℝ (b p) :=
    funext fun x => fderiv_add ((h.smooth p).differentiable (by simp) x)
      ((g.smooth p).differentiable (by simp) x)
  simp_rw [hd]
  exact h.next.add g.next

theorem Twice.mul (h : Twice a) (g : Twice b) : Twice (fun p => a p * b p) := by
  refine ⟨h.toJoint.smul g.toJoint,?_⟩
  have hd (p) : fderiv ℝ (a p * b p) =
      a p • fderiv ℝ (b p) + b p • fderiv ℝ (a p) :=
    funext fun x => fderiv_mul ((h.smooth p).differentiable (by simp) x)
      ((g.smooth p).differentiable (by simp) x)
  simp_rw [hd]
  exact (h.toJoint.smul g.next).add (g.toJoint.smul h.next)

end Planar.WallData
