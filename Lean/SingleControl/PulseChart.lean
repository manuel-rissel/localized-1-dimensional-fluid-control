module

public import SingleControl.PulseCartesian
public import Boundary.Transit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The physical normal chart

The coordinate map is γ(s) - d n(s), with arclength parameter s and
outward unit normal n. We derive both coordinate derivatives, the
Jacobian determinant and the second derivative of a parallel curve.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)


def rotate (v : Plane) : Plane := (-v.2,v.1)
def dot (v w : Plane) : ℝ := v.1*w.1 + v.2*w.2

structure Frame (L : ℝ) where
  point : ℝ → Plane
  n : ℝ → Plane
  k : ℝ → ℝ
  length : 0 < L
  period : Function.Periodic point L
  periodN : Function.Periodic n L
  periodK : Function.Periodic k L
  unit : ∀ s, (n s).1^2 + (n s).2^2 = 1
  dpoint : ∀ s, HasDerivAt point (rotate (n s)) s
  dn : ∀ s, HasDerivAt n (k s • rotate (n s)) s
  smoothK : ContDiff ℝ (⊤ : ℕ∞) k

namespace Frame
variable {L : ℝ} (f : Frame L)

def T (s : ℝ) := rotate (f.n s)
def chart (s d : ℝ) := f.point s - d • f.n s
def map (x : Plane) := f.chart x.1 x.2
def J (s d : ℝ) := 1-f.k s*d

@[fun_prop] lemma cp : Continuous f.point :=
  continuous_iff_continuousAt.mpr fun s => (f.dpoint s).continuousAt

@[fun_prop] lemma cn : Continuous f.n :=
  continuous_iff_continuousAt.mpr fun s => (f.dn s).continuousAt

@[fun_prop] lemma ct : Continuous f.T := by unfold T rotate; fun_prop

@[fun_prop] lemma ck : Continuous f.k := f.smoothK.continuous

@[fun_prop] lemma cmap : Continuous f.map := by unfold map chart; fun_prop

@[simp] lemma at_wall (s : ℝ) : f.chart s 0 = f.point s := by simp [chart]
@[simp] lemma add_period (s d : ℝ) : f.chart (s+L) d = f.chart s d := by
  rw [chart,chart,f.period s,f.periodN s]
@[simp] lemma add_period_T (s : ℝ) : f.T (s+L) = f.T s := by rw [T,T,f.periodN s]
@[simp] lemma add_period_J (s d : ℝ) : f.J (s+L) d = f.J s d := by rw [J,J,f.periodK s]

lemma dT (s : ℝ) : HasDerivAt f.T ((-f.k s) • f.n s) s := by
  have h₁ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (f.dn s)
  have h₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (f.dn s)
  have h := h₁.neg.prodMk h₂
  refine h.congr_deriv ?_
  ext <;> simp [rotate]

lemma ds (s d : ℝ) :
    HasDerivAt (fun x => f.chart x d) (f.J s d • f.T s) s := by
  refine ((f.dpoint s).sub ((f.dn s).const_smul d)).congr_deriv ?_
  rw [T,J,sub_smul,one_smul,smul_smul,mul_comm]

lemma dd (s d : ℝ) : HasDerivAt (f.chart s) (-f.n s) d := by
  refine (((hasDerivAt_id' d).smul_const (f.n s)).const_sub (f.point s)).congr_deriv ?_
  simp

lemma dss (s d : ℝ) : HasDerivAt (fun x => f.J x d • f.T x)
    ((-(deriv f.k s)*d) • f.T s + f.J s d • ((-f.k s) • f.n s)) s := by
  have hk := ((contDiff_infty_iff_deriv.mp f.smoothK).1 s).hasDerivAt
  refine (((hk.mul_const d).const_sub 1).smul (f.dT s)).congr_deriv ?_
  simp [J,add_comm]

lemma diff (x : Plane) : DifferentiableAt ℝ f.map x :=
  ((f.dpoint x.1).differentiableAt.comp x differentiableAt_fst).sub
    (differentiableAt_snd.smul ((f.dn x.1).differentiableAt.comp x differentiableAt_fst))

lemma column₁ (s d : ℝ) : fderiv ℝ f.map (s,d) (1,0) = f.J s d • f.T s := by
  have h := (f.diff (s,d)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s d))
  exact h.unique (f.ds s d)

lemma column₂ (s d : ℝ) : fderiv ℝ f.map (s,d) (0,1) = -f.n s := by
  have h := (f.diff (s,d)).hasFDerivAt.comp_hasDerivAt d
    ((hasDerivAt_const d s).prodMk (hasDerivAt_id' d))
  exact h.unique (f.dd s d)

lemma jacobian (s d : ℝ) :
    LinearMap.det (fderiv ℝ f.map (s,d)).toLinearMap = f.J s d := by
  rw [LocalizedBoundary.Transit.det_columns,f.column₁,f.column₂]
  simp [T,rotate,LocalizedBoundary.Transit.area]
  linear_combination f.J s d * f.unit s

lemma decompose (v : Plane) (s : ℝ) :
    v = dot v (f.T s) • f.T s + dot v (f.n s) • f.n s := by
  ext <;> simp [T,rotate,dot]
  · linear_combination -v.1 * f.unit s
  · linear_combination -v.2 * f.unit s

end Frame
end SingleControl.Pulse.Cartesian
