module

public import SingleControl.CollarProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exact tangential and normal derivatives of the wave packet
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open Real
namespace Profile

variable {L R h : ℝ} (p : Profile L R)

theorem ts (h s d : ℝ) :
    HasDerivAt (fun u => p.tail h u d) (p.tail h s d * (-deriv p.V s * d / h)) s :=
  (((dh p.smV s).neg.mul_const d).div_const h).exp

theorem td (h s d : ℝ) :
    HasDerivAt (p.tail h s) (p.tail h s d * (-p.V s / h)) d := by
  refine ((((hasDerivAt_id' d).const_mul (-p.V s)).div_const h).exp).congr_deriv ?_
  rw [mul_one]
  rfl

theorem xs (h s : ℝ) :
    HasDerivAt (fun u => p.X (p.Q u/h)) (deriv p.X (p.Q s/h) * (deriv p.Q s/h)) s :=
  (dh p.smX _).comp s ((dh p.smQ s).div_const h)

theorem xss (h s : ℝ) :
    HasDerivAt (fun u => deriv p.X (p.Q u/h))
      (-p.n^2 * p.X (p.Q s/h) * (deriv p.Q s/h)) s := by
  rw [← p.second]
  exact (dh (smooth_deriv p.smX) _).comp s ((dh p.smQ s).div_const h)

def Fs (h s d : ℝ) :=
  h * p.cut.χ d * p.tail h s d * ((h * deriv p.S s - d * deriv p.V s * p.S s) * p.X (p.Q s/h) +
    p.S s * deriv p.Q s * deriv p.X (p.Q s/h))

def Fd (h s d : ℝ) :=
  h * p.S s * p.tail h s d * p.X (p.Q s/h) * (h * deriv p.cut.χ d - p.V s * p.cut.χ d)

theorem ds (hh : 0 < h) (s d : ℝ) :
    deriv (fun u => p.F h (u,d)) s = p.Fs h s d := by
  refine ((((dh p.smS s).const_mul (h^2)).mul_const (p.cut.χ d)).mul
    (p.ts h s d) |>.mul (p.xs h s)).deriv.trans ?_
  unfold Fs
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem dd (hh : 0 < h) (s d : ℝ) :
    deriv (fun u => p.F h (s,u)) d = p.Fd h s d := by
  refine ((((dh p.cut.smooth d).const_mul (h^2 * p.S s)).mul (p.td h s d)).mul_const
    (p.X (p.Q s/h))).deriv.trans ?_
  unfold Fd
  field_simp
  ring

def Fss (h s d : ℝ) :=
  p.cut.χ d * p.tail h s d *
    (((h^2 * deriv (deriv p.S) s - h*d*deriv (deriv p.V) s * p.S s -
      2*h*d*deriv p.V s * deriv p.S s + d^2 * deriv p.V s ^ 2 * p.S s -
      p.n^2 * deriv p.Q s ^ 2 * p.S s) * p.X (p.Q s/h)) +
      ((2*(h*deriv p.S s - d*deriv p.V s*p.S s)*deriv p.Q s +
        h * deriv (deriv p.Q) s * p.S s) * deriv p.X (p.Q s/h)))

def Fdd (h s d : ℝ) :=
  p.S s * p.tail h s d * p.X (p.Q s/h) *
    (h^2 * deriv (deriv p.cut.χ) d - 2*h*p.V s*deriv p.cut.χ d + p.V s ^ 2 * p.cut.χ d)

theorem second_d (hh : 0 < h) (s d : ℝ) :
    deriv (deriv fun u => p.F h (s,u)) d = p.Fdd h s d := by
  rw [funext (fun t => p.dd hh s t)]
  have h₁ := ((p.td h s d).const_mul (h*p.S s)).mul_const (p.X (p.Q s/h))
  have h₂ := ((dh (smooth_deriv p.cut.smooth) d).const_mul h).sub
    ((dh p.cut.smooth d).const_mul (p.V s))
  refine (h₁.mul h₂).deriv.trans ?_
  unfold Fdd
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem second_s (hh : 0 < h) (s d : ℝ) :
    deriv (deriv fun u => p.F h (u,d)) s = p.Fss h s d := by
  rw [funext (fun t => p.ds hh t d)]
  have h₁ := (p.ts h s d).const_mul (h * p.cut.χ d)
  have h₂ := ((dh (smooth_deriv p.smS) s).const_mul h).sub
    (((dh (smooth_deriv p.smV) s).const_mul d).mul (dh p.smS s))
  have h₃ := (((dh p.smS s).mul (dh (smooth_deriv p.smQ) s)).mul (p.xss h s))
  refine (h₁.mul ((h₂.mul (p.xs h s)).add h₃)).deriv.trans ?_
  unfold Fss
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  field_simp
  ring

end Profile
end SingleControl.CollarWave
