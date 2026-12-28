module

public import SingleControl.PulseCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# A heat potential with a linear boundary trace

Integrating the Gaussian tail in time produces a heat solution with trace
proportional to elapsed time. We compute its derivatives along arbitrary
differentiable curves in the time and space variables. The joint estimates at
the moving wall will only need the boundedness and the decay below.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Heat
open Set MeasureTheory Filter Topology Real

def Q (x : ℝ) : ℝ := exp (-(x^2))
def tail (x : ℝ) : ℝ := ∫ y in Ioi x, Q y

lemma Q_pos (x : ℝ) : 0 < Q x := exp_pos _
lemma Q_le (x : ℝ) : |Q x| ≤ 1 := by
  rw [abs_of_pos (Q_pos x)]
  exact exp_le_one_iff.2 (neg_nonpos.mpr (sq_nonneg _))

lemma intQ : Integrable Q := by
  unfold Q
  simpa using integrable_exp_neg_mul_sq (b := (1:ℝ)) zero_lt_one

lemma tail_nonneg (x : ℝ) : 0 ≤ tail x :=
  setIntegral_nonneg measurableSet_Ioi fun y _ => (Q_pos y).le

lemma tail_zero : 0 < tail 0 := by
  have h : tail 0 = √π / 2 := by simpa [tail,Q] using integral_gaussian_Ioi 1
  rw [h]
  positivity

lemma tail_bound (x : ℝ) : |tail x| ≤ ∫ y, Q y := by
  rw [abs_of_nonneg (tail_nonneg x)]
  exact setIntegral_le_integral intQ (.of_forall fun y => (Q_pos y).le)

lemma Q_decay (x : ℝ) : |Q x| ≤ exp 9 * exp (-6*x) := by
  rw [abs_of_pos (Q_pos x), Q, ← exp_add, exp_le_exp]
  nlinarith [sq_nonneg (x-3)]

lemma tail_decay (x : ℝ) : |tail x| ≤ exp 9 * exp (-6*x) := by
  rw [abs_of_nonneg (tail_nonneg x), tail]
  refine (integral_mono (intQ.restrict (s := Ioi x))
    ((integrableOn_exp_mul_Ioi (show (-6:ℝ) < 0 by norm_num) x).const_mul (exp 9))
    (fun y => (le_abs_self _).trans (Q_decay y))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
  exact mul_le_mul_of_nonneg_left (by linarith [exp_pos (-6*x)]) (exp_pos _).le

@[fun_prop] lemma contQ : Continuous Q := by unfold Q; fun_prop

lemma deriv_tail (x : ℝ) : HasDerivAt tail (-Q x) x := by
  have eq : tail = fun u => tail 0 - ∫ y in (0:ℝ)..u, Q y := by
    funext u
    simp only [tail, ← intervalIntegral.integral_Ioi_sub_Ioi'
      (intQ.restrict (s := Ioi 0)) (intQ.restrict (s := Ioi u)), sub_sub_cancel]
  rw [eq]
  simpa using (intervalIntegral.integral_hasDerivAt_right
    (contQ.intervalIntegrable 0 x) (contQ.stronglyMeasurableAtFilter _ _)
    (contQ.continuousAt (x := x))).const_sub (tail 0)

@[fun_prop] lemma contTail : Continuous tail :=
  continuous_iff_continuousAt.mpr fun x => (deriv_tail x).continuousAt

/-- Similarity variable for the heat kernel. -/
def X (u w : ℝ) : ℝ := w / (2 * √u)
def F (u w : ℝ) : ℝ := tail (X u w)
def J (u w : ℝ) : ℝ := w * F u w - √u * Q (X u w)
def G (u w : ℝ) : ℝ := u * F u w + w/2 * J u w

section
variable {u w : ℝ → ℝ} {u' w' t : ℝ}

lemma diffX (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) (hp : 0 < u t) :
    HasDerivAt (fun y => X (u y) (w y)) ((w'/2 - u' * w t/(4*u t))/√(u t)) t := by
  have hs := sqrt_pos.2 hp
  refine (hw.div ((hu.sqrt hp.ne').const_mul 2) (by positivity)).congr_deriv ?_
  field_simp
  rw [sq_sqrt hp.le]
  ring

lemma diffF (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) (hp : 0 < u t) :
    HasDerivAt (fun y => F (u y) (w y))
      (-Q (X (u t) (w t)) * ((w'/2 - u' * w t/(4*u t))/√(u t))) t :=
  (deriv_tail _).comp t (diffX hu hw hp)

lemma diffJ (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) (hp : 0 < u t) :
    HasDerivAt (fun y => J (u y) (w y))
      (w' * F (u t) (w t) - u'/(2*√(u t)) * Q (X (u t) (w t))) t := by
  have hs := sqrt_pos.2 hp
  refine ((hw.fun_mul (diffF hu hw hp)).fun_sub
    ((hu.sqrt hp.ne').fun_mul (((diffX hu hw hp).pow 2).neg.exp))).congr_deriv ?_
  simp only [Pi.neg_apply,Pi.pow_apply,Q, X, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  ring

lemma diffG (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) (hp : 0 < u t) :
    HasDerivAt (fun y => G (u y) (w y))
      (u' * F (u t) (w t) + w' * J (u t) (w t)) t := by
  have hs := sqrt_pos.2 hp
  refine ((hu.fun_mul (diffF hu hw hp)).fun_add
    ((hw.div_const 2).fun_mul (diffJ hu hw hp))).congr_deriv ?_
  simp only [J]
  field_simp
  ring_nf
  rw [sq_sqrt hp.le]
  ring

end
end SingleControl.Pulse.Heat
