module

public import SingleControl.PulseChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The Cartesian equation in collar coordinates

The rotation of the orthonormal frame preserves the trace of the spatial
Hessian. Differentiation along the parallel curves supplies the two
curvature terms in the Laplacian.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

private lemma split_plane (v : Plane) :
    v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by simp

private lemma bilinear (A : Plane →L[ℝ] Plane →L[ℝ] ℝ) (v : Plane) :
    A v v = v.1^2 * A (1,0) (1,0) + v.2^2 * A (0,1) (0,1) +
      v.1*v.2*(A (1,0) (0,1) + A (0,1) (1,0)) := by
  calc A v v
      = A (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane))
          (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) :=
          congrArg₂ (fun x y => A x y) (split_plane v) (split_plane v)
    _ = _ := by
      simp only [map_add,map_smul,add_apply,
        smul_apply,smul_eq_mul]
      ring

namespace Frame
variable {L δ t s d ρ e B : ℝ} (f : Frame L) {A : Set Plane} {b : ℝ → ℝ}
  {Y : Plane → Plane} {u : Flow}

lemma trace_identity (A : Plane →L[ℝ] Plane →L[ℝ] ℝ) (s : ℝ) :
    A (f.T s) (f.T s) + A (f.n s) (f.n s) = A (1,0) (1,0) + A (0,1) (0,1) := by
  rw [bilinear A (f.T s),bilinear A (f.n s)]
  simp only [T,rotate]
  linear_combination (A (1,0) (1,0) + A (0,1) (0,1)) * f.unit s

def mu (s d : ℝ) := 1 / f.J s d ^ 2
def beta (s d : ℝ) := deriv f.k s * d / f.J s d ^ 3
def gamma (s d : ℝ) := -f.k s / f.J s d
def U (Y : Plane → Plane) (s d : ℝ) := dot (Y (f.chart s d)) (f.T s) / f.J s d
def V (Y : Plane → Plane) (s d : ℝ) := -dot (Y (f.chart s d)) (f.n s)
def flux (Y : Plane → Plane) (s : ℝ) := dot (Y (f.point s)) (f.n s)
def pull (u : Flow) : Field := fun t s d => u t (f.chart s d)

set_option maxHeartbeats 800000 in
def jet (h : ClassicalFlow A Y b e ρ u)
    (hin : ∀ x, ∀ y ∈ Ioo 0 (2*δ), f.chart x y ∈ interior A)
    (ht : t ∈ Ioo (e-ρ^2) e) (s : ℝ) (hd : d ∈ Ioo 0 (2*δ)) :
    Jet (f.pull u) (2*δ) t s d where
  time := laplace (u t) (f.chart s d) -
    b (phase e ρ t) / ρ * fderiv ℝ (u t) (f.chart s d) (Y (f.chart s d))
  tangent := fun x => fderiv ℝ (u t) (f.chart x d) (f.J x d • f.T x)
  normal := fun y => fderiv ℝ (u t) (f.chart s y) (-f.n s)
  ss := Hess (u t) (f.chart s d) (f.J s d • f.T s) (f.J s d • f.T s) +
    fderiv ℝ (u t) (f.chart s d)
      ((-(deriv f.k s)*d) • f.T s + f.J s d • ((-f.k s) • f.n s))
  zz := Hess (u t) (f.chart s d) (-f.n s) (-f.n s)
  dt := h.pde t ht _ (hin s d hd)
  ds x := (h.first t ht _ (hin x d hd)).hasFDerivAt.comp_hasDerivAt (f := fun w => f.chart w d) x (f.ds x d)
  dz y hy := (h.first t ht _ (hin s y hy)).hasFDerivAt.comp_hasDerivAt y (f.dd s y)
  dss := ((h.second t ht _ (hin s d hd)).hasFDerivAt.comp_hasDerivAt (f := fun x => f.chart x d) s
    (f.ds s d)).clm_apply (f.dss s d)
  dzz := by
    refine (((h.second t ht _ (hin s d hd)).hasFDerivAt.comp_hasDerivAt d
      (f.dd s d)).clm_apply (hasDerivAt_const d (-f.n s))).congr_deriv ?_
    rw [map_zero,add_zero]
    rfl

set_option maxHeartbeats 800000 in
theorem coordinate_equation (h : ClassicalFlow A Y b e ρ u)
    (hin : ∀ x, ∀ y ∈ Ioo 0 (2*δ), f.chart x y ∈ interior A)
    (ht : t ∈ Ioo (e-ρ^2) e) (s : ℝ) (hd : d ∈ Ioo 0 (2*δ)) (hj : 0 < f.J s d) :
    (f.jet h hin ht s hd).res (f.mu s d)
      (f.beta s d - b (phase e ρ t) / ρ * f.U Y s d)
      (f.gamma s d - b (phase e ρ t) / ρ * f.V Y s d) = 0 := by
  have hY := congrArg (fderiv ℝ (u t) (f.chart s d)) (f.decompose (Y (f.chart s d)) s)
  simp only [map_add,map_smul,smul_eq_mul] at hY
  simp only [Jet.res,jet,mu,beta,gamma,U,V,laplace,← f.trace_identity _ s,hY,
    map_smul,map_add,map_neg,neg_apply,smul_apply,smul_eq_mul]
  field_simp
  ring

end Frame
end SingleControl.Pulse.Cartesian
