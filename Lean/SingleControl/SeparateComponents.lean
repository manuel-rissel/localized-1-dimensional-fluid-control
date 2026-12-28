module
public import SingleControl.SeparateCollarChart
public import SingleControl.Branch
import Mathlib.Tactic.Ring

/-! # Tangential and inward wall components in physical arclength -/
@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Inlet SingleControl.Rigidity
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t s : ℝ}

/-- Cartesian velocity, with the same Euclidean pairing as the weak wall data. -/
def components (c : Arcs Ω Γ) (F : Plane → Vec) (s : ℝ) : ℝ × ℝ :=
  (⟪F (c.ξ s),turn (c.n s)⟫_ℝ, ⟪F (c.ξ s),-c.n s⟫_ℝ)

def Jgrad (f : Plane → ℝ) (z : Plane) : Vec := turn (gradient f z)

theorem components_continuous (c : Arcs Ω Γ) {F : Plane → Vec} (h : Continuous F) :
    Continuous (components c F) :=
  ((h.comp c.smooth.continuous).inner (turn.continuous.comp c.regular.continuous)).prodMk
    ((h.comp c.smooth.continuous).inner c.regular.continuous.neg)

theorem Jgrad_continuous {f : Plane → ℝ} (h : ContDiff ℝ ∞ f) : Continuous (Jgrad f) :=
  turn.continuous.comp (continuous_gradient h)

theorem components_neg (c : Arcs Ω Γ) (F : Plane → Vec) (s : ℝ) :
    components c (-F) s = (-(components c F s).1,-(components c F s).2) := by
  simp [components]

theorem tangent_Jgrad (c : Arcs Ω Γ) (f : Plane → ℝ) (s : ℝ) :
    (components c (Jgrad f) s).1 = fderiv ℝ f (c.ξ s) ((inlet c).normal s) := by
  have hn : (inlet c).normal s =
      c.n s 0 • ((1,0) : Plane) + c.n s 1 • ((0,1) : Plane) := by
    ext <;> simp [inlet,Arc.normal]
  rw [hn,map_add,map_smul,map_smul]
  simp [components,Jgrad,PiLp.inner_apply,Fin.sum_univ_two]
  ring

theorem inward_Jgrad {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hs : s ∈ Ioo 0 c.L) :
    (components c (Jgrad f) s).2 = deriv (f ∘ c.ξ) s := by
  have hγ : HasDerivAt c.ξ (arcT (inlet c) s) s := point_derivative (frenet_inlet c) hs
  have ht : arcT (inlet c) s =
      (-c.n s 1) • ((1,0) : Plane) + c.n s 0 • ((0,1) : Plane) := by
    ext <;> simp [arcT,inlet]
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hγ).deriv,
    ht,map_add,map_smul,map_smul]
  simp [components,Jgrad,PiLp.inner_apply,Fin.sum_univ_two]

theorem tangent_minus (c : Arcs Ω Γ) (f : Plane → ℝ) (s : ℝ) :
    (components c (-Jgrad f) s).1 = wallD c f s := by
  simp only [components_neg,tangent_Jgrad,wallD,map_neg]

/-- The supplied tangential entry is the one for the inward lift Y.
The fixed extra probe is the opposite field X. -/
def tangentialY (c : Arcs Ω Γ) (ψ : Plane → ℝ) (s : ℝ) :=
  (components c (-Jgrad ψ) s).1

theorem tangentialY_continuous (c : Arcs Ω Γ) {ψ : Plane → ℝ} (h : ContDiff ℝ ∞ ψ) :
    Continuous (tangentialY c ψ) :=
  (components_continuous c (Jgrad_continuous h).neg).fst

theorem Xtest_physical (B : Band p t) (i : Fibre p t) {ψ : Plane → ℝ}
    (hf : ContDiff ℝ ∞ ψ) (hd : ∀ y ∈ Ioo 0 c.L, deriv (ψ ∘ c.ξ) y = -p.u y)
    (hs : s ∈ Ioo B.low B.high) :
    B.Xtest i (tangentialY c ψ) s = B.probe i (components c (Jgrad ψ)) s := by
  have hi := positive_preimage p (B.positive.trans hs.1) (B.right s hs i)
  simp only [Band.Xtest,Band.probe,tangentialY,components_neg,inward_Jgrad hf hi,
    hd _ hi,B.right s hs i]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

end SingleControl.Separate
