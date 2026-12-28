module

public import SingleControl.CollarSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Factoring the metric and eikonal errors in the Laplacian
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1400000

open Real
namespace Profile

variable {L R δ : ℝ} (p : Profile L R) (f : Frame L)

def metric (s d : ℝ) := (f.k s ^ 2 * d - 2*f.k s) * f.mu s d

theorem metric_identity (s d : ℝ) (hj : 0 < f.J s d) :
    d * metric f s d = 1 - f.mu s d := by
  unfold metric Frame.mu
  field_simp
  unfold Frame.J
  ring

/-- z is the damped exponential and u is z times d/h.
Every factor is continuous even at h = 0. -/
def residual (v : Sample) : ℝ :=
  let s := v.1.1.1
  let d := v.1.1.2
  let h := v.1.2
  let z := v.2.1.1
  let u := v.2.1.2
  let x := v.2.2.1
  let y := v.2.2.2
  f.mu s d * p.cut.χ d *
    (((h*deriv (deriv p.S) s - d*deriv (deriv p.V) s * p.S s -
        2*d*deriv p.V s * deriv p.S s) * z + d * deriv p.V s ^ 2 * p.S s * u) * x +
      (2*(deriv p.S s*z - deriv p.V s*p.S s*u)*deriv p.Q s +
        deriv (deriv p.Q) s * p.S s * z) * y) +
  p.S s * x * ((h*deriv (deriv p.cut.χ) d - 2*p.V s*deriv p.cut.χ d)*z +
    p.V s ^ 2 * p.cut.χ d * metric f s d * u) +
  f.beta s d * p.cut.χ d * z * ((h * deriv p.S s - d * deriv p.V s * p.S s) * x +
      p.S s * deriv p.Q s * y) +
  f.gamma s d * p.S s * z * x * (h * deriv p.cut.χ d - p.V s * p.cut.χ d)

theorem laplace_identity {h : ℝ} (hh : 0 < h) (c s d : ℝ) (hj : 0 < f.J s d) :
    chartLaplacian f (p.F h) s d =
      p.residual f (p.sample c h s d) * h * exp (-(c*(d/h))) := by
  rw [chartLaplacian,p.second_s hh,p.second_d hh,p.ds hh,p.dd hh]
  simp only [Fss,Fdd,Fs,Fd,residual,sample,p.factor c h s d,← p.cancel s]
  generalize exp (-(c*(d/h))) = a
  generalize exp (-(p.V s-c)*(d/h)) = z
  generalize p.X (p.Q s/h) = x
  generalize deriv p.X (p.Q s/h) = y
  field_simp
  linear_combination -p.S s * x * p.V s ^ 2 * p.cut.χ d * a * z * metric_identity f s d hj

theorem continuous_residual {Ω E : Set Plane} (b : Band f Ω E δ R) (c : ℝ) :
    ContinuousOn (p.residual f) (box L δ c p.n) := by
  have h₁ := (smooth_deriv p.smS).continuous
  have h₂ := (smooth_deriv (smooth_deriv p.smS)).continuous
  have h₃ := (smooth_deriv p.smV).continuous
  have h₄ := (smooth_deriv (smooth_deriv p.smV)).continuous
  have h₅ := (smooth_deriv p.smQ).continuous
  have h₆ := (smooth_deriv (smooth_deriv p.smQ)).continuous
  have h₇ := (smooth_deriv p.cut.smooth).continuous
  have h₈ := (smooth_deriv (smooth_deriv p.cut.smooth)).continuous
  have h₉ := (smooth_deriv f.smoothK).continuous
  have hS := p.smS.continuous
  have hV := p.smV.continuous
  have hχ := p.cut.smooth.continuous
  have hk := f.smoothK.continuous
  intro v hv
  have hJ := p.jac b c v hv
  have h₀ : 0 < 1 - f.k v.1.1.1 * v.1.1.2 := hJ
  apply ContinuousAt.continuousWithinAt
  unfold residual metric Frame.mu Frame.beta Frame.gamma Frame.J
  fun_prop (disch := positivity)

end Profile
end SingleControl.CollarWave
