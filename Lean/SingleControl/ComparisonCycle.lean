module
public import SingleControl.CubicGain
public import SingleControl.FlowJet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Exact forward and reverse comparison paths -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff

variable {K D : Set Plane} {u v : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow D v)

def plus (σ s : ℝ) (x : Plane) :=
  Y.Φ (σ * P s) (Z.Φ (σ^3 * accrued s) x)

def minus (σ s : ℝ) (x : Plane) := Y.Φ (-σ * P s) x

def push (t : ℝ) (x : Plane) :=
  fderiv ℝ (Y.Φ t) (Y.Φ (-t) x) (Z.Z (Y.Φ (-t) x))

theorem start_plus (σ : ℝ) (x : Plane) : plus Y Z σ 0 x = x := by
  simp [plus,P_zero,accrued_zero,Y.identity,Z.identity]

theorem start_minus (σ : ℝ) (x : Plane) : minus Y σ 0 x = x := by
  simp [minus,P_zero,Y.identity]

theorem cycle (σ : ℝ) (x : Plane) :
    minus Y σ 1 (plus Y Z σ 1 x) = Z.Φ (σ^3 * gain) x := by
  simp only [minus,plus,P_one,mul_one,← Y.group,neg_add_cancel,Y.identity,gain]

theorem spatial (t : ℝ) (x w : Plane) :
    fderiv ℝ (joint Y) (t,x) (0,w) = fderiv ℝ (Y.Φ t) x w := by
  have hf := (Y.joint.differentiable (by simp) (t,x)).hasFDerivAt
  have h := hf.comp x ((hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  change HasFDerivAt (Y.Φ t) _ x at h
  rw [h.fderiv]
  rfl

theorem plus_curve (σ s : ℝ) (x : Plane) :
    HasDerivAt (fun r => plus Y Z σ r x)
      ((σ*ψ s) • Y.Z (plus Y Z σ s x) +
        (σ^3*moment s) • push Y Z (σ*P s) (plus Y Z σ s x)) s := by
  let z := Z.Φ (σ^3*accrued s) x
  have hz : HasDerivAt (fun r => Z.Φ (σ^3 * accrued r) x)
      ((σ^3*moment s) • Z.Z z) s :=
    (Z.curve x _).scomp s ((accrued_deriv s).const_mul (σ^3))
  have h := ((Y.joint.differentiable (by simp) (σ*P s,z)).hasFDerivAt.comp_hasDerivAt s
    (((P_deriv s).const_mul σ).prodMk hz))
  have he : Y.Φ (-(σ*P s)) (plus Y Z σ s x) = z := by
    simp [plus,← Y.group,Y.identity,z]
  have hl : fderiv ℝ (joint Y) (σ*P s,z) (σ*ψ s,(σ^3*moment s) • Z.Z z) =
      (σ*ψ s) • Y.Z (plus Y Z σ s x) +
        (σ^3*moment s) • push Y Z (σ*P s) (plus Y Z σ s x) := by
    rw [split (σ*ψ s),map_add,map_smul,time,spatial,map_smul,push,he]
    rfl
  exact h.congr_deriv hl

theorem minus_curve (σ s : ℝ) (x : Plane) :
    HasDerivAt (fun r => minus Y σ r x) ((-σ*ψ s) • Y.Z (minus Y σ s x)) s :=
  (Y.curve x _).scomp s ((P_deriv s).const_mul (-σ))

end SingleControl.Reversal
