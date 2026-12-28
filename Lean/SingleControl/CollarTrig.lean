module

public import SingleControl.CollarLaplacian
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real scalar phases and the Hamiltonian vector field
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 600000

open WavePacket Real

theorem smooth_deriv {p : ℝ → ℝ} (h : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (deriv p) :=
  (contDiff_infty_iff_deriv.mp h).2

theorem dh {p : ℝ → ℝ} (h : ContDiff ℝ ∞ p) (s : ℝ) : HasDerivAt p (deriv p s) s :=
  (h.differentiable (by simp) s).hasDerivAt

theorem periodic_deriv {L : ℝ} {p : ℝ → ℝ} (h : Function.Periodic p L) :
    Function.Periodic (deriv p) L := by
  intro s
  rw [← deriv_comp_add_const,show (fun x => p (x+L)) = p from funext h]

def trig (n : ℝ) (sine : Bool) (x : ℝ) : ℝ :=
  if sine then sin (n*x) else cos (n*x)

theorem trig_smooth (n : ℝ) (sine : Bool) : ContDiff ℝ ∞ (trig n sine) := by
  cases sine
  · exact (contDiff_const.mul contDiff_id).cos
  · exact (contDiff_const.mul contDiff_id).sin

theorem trig_deriv (n : ℝ) (sine : Bool) :
    deriv (trig n sine) = fun x => if sine then cos (n*x)*n else -sin (n*x)*n := by
  funext x
  have h := (hasDerivAt_id' x).const_mul n
  simp only [mul_one] at h
  cases sine
  · exact h.cos.deriv
  · exact h.sin.deriv

theorem trig_second (n : ℝ) (sine : Bool) (x : ℝ) :
    deriv (deriv (trig n sine)) x = -n^2*trig n sine x := by
  have h := (hasDerivAt_id' x).const_mul n
  simp only [mul_one] at h
  rw [trig_deriv]
  cases sine
  · exact (h.sin.neg.mul_const n).deriv.trans (by simp only [trig,Bool.false_eq_true,ite_false];ring)
  · exact (h.cos.mul_const n).deriv.trans (by simp only [trig,ite_true];ring)

theorem trig_bound (n : ℝ) (sine : Bool) (x : ℝ) : |trig n sine x| ≤ 1 := by
  cases sine
  · exact abs_cos_le_one _
  · exact abs_sin_le_one _

theorem trig_deriv_bound (n : ℝ) (sine : Bool) (x : ℝ) : |deriv (trig n sine) x| ≤ |n| := by
  rw [trig_deriv]
  cases sine <;> simp only [Bool.false_eq_true,ite_true,ite_false,abs_mul,abs_neg]
  · exact (mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
  · exact (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)

theorem field_formula (n : ℤ) (sine : Bool) (x D : ℝ) :
    field (if sine then imPart (mode n) else rePart (mode n)) (x,D) =
      (|(n:ℝ)| * exp (-|(n:ℝ)| *D) * trig n sine x, exp (-|(n:ℝ)| *D) * deriv (trig n sine) x) := by
  have hh : (if sine then imPart (mode n) else rePart (mode n)) =
      fun t d => exp (-|(n:ℝ)| *d) * trig n sine t := by
    funext t d
    cases sine <;> simp [trig,imPart,rePart,mode,wave_im,wave_re]
  rw [hh]
  have ht := ((hasDerivAt_id' D).const_mul (-|(n:ℝ)|)).exp.mul_const (trig n sine x)
  have hx := (dh (trig_smooth n sine) x).const_mul (exp (-|(n:ℝ)| *D))
  simp only [field,dx,dd,ht.deriv,hx.deriv]
  congr 1
  ring

end SingleControl.CollarWave
