module
public import SingleControl.FlowClock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The angular speed on a homogeneous Hamiltonian level -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter MeasureTheory
open scoped ContDiff Topology

def wedge (x y : Plane) : ℝ := x.1*y.2 - x.2*y.1

theorem linear (L : Plane →L[ℝ] ℝ) (x : Plane) :
    L x = x.1 * L (1,0) + x.2 * L (0,1) := by
  calc
    _ = L (x.1 • (1,0) + x.2 • (0,1)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem speed {ψ : Plane → ℝ} {p x y : Plane} {v : ℝ}
    (h : fderiv ℝ ψ p x ≠ 0) (hy : fderiv ℝ ψ p y = 0)
    (hv : wedge x y = v * fderiv ℝ ψ p x) :
    y = v • Extension.field ψ p := by
  let L := fderiv ℝ ψ p
  change L x ≠ 0 at h
  change L y = 0 at hy
  change wedge x y = v * L x at hv
  have h₁ : L x * y.1 = L y * x.1 - wedge x y * L (0,1) := by
    rw [linear L x,linear L y,wedge]
    ring
  have h₂ : L x * y.2 = L y * x.2 + wedge x y * L (1,0) := by
    rw [linear L x,linear L y,wedge]
    ring
  rw [hy,hv] at h₁ h₂
  apply Prod.ext
  · change y.1 = v * -L (0,1)
    apply mul_left_cancel₀ h
    rw [h₁]
    ring
  · change y.2 = v * L (1,0)
    apply mul_left_cancel₀ h
    rw [h₂]
    ring

structure Box where
  o : Plane
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

namespace Box
open Real
variable (B : Box)

def ray (t : ℝ) : Plane := (B.a*cos t,B.b*sin t)
def point (t d : ℝ) := B.o + d • B.ray t

theorem angular {r : ℝ → ℝ} {t : ℝ} (hr : DifferentiableAt ℝ r t) :
    ∃ y : Plane, HasDerivAt (fun s => B.point s (r s)) y t ∧
      wedge (B.point t (r t) - B.o) y = B.a * B.b * (r t)^2 := by
  have hx := (Real.hasDerivAt_cos t).const_mul B.a
  have hy := (Real.hasDerivAt_sin t).const_mul B.b
  have hd := (hr.hasDerivAt.smul (hx.prodMk hy)).const_add B.o
  refine ⟨_,hd,?_⟩
  simp only [point,ray,add_sub_cancel_left,wedge,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,smul_eq_mul]
  linear_combination B.a * B.b * (r t)^2 * Real.sin_sq_add_cos_sq t

end Box
end SingleControl.Hamilton
