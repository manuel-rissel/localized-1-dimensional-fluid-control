module

public import SingleControl.PulseDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential decay at all positive depths

A Gaussian estimate supplies three factors of the exponential weight.
Two of them absorb the two powers of the displacement in the heat potential.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Heat.Drift
open Set MeasureTheory Real

variable (P : Drift)

def E : ℝ := exp (9+3*P.A)
def L : ℝ := (P.A+2) * P.E
def N : ℝ := P.E + (P.A+2) * P.L

lemma nonnegN : 0 ≤ P.N := by
  have h := P.nn
  unfold N L E
  positivity

theorem decay {t s z : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hs : -1 ≤ s) (hst : s < t) (hu : t-s ≤ 1) (hz : 0 ≤ z) :
    |P.R t s z| ≤ P.N * exp (-z) ∧ |P.Z t s z| ≤ P.N * exp (-z) ∧
    |P.Y t s z| ≤ P.N * exp (-z) ∧ |P.T t s z| ≤ P.N * exp (-z) := by
  have hA := P.nn
  have hE : 0 ≤ P.E := (exp_pos _).le
  have hL : 0 ≤ P.L := by unfold L; positivity
  have hτ := sub_pos.mpr hst
  have hq := sqrt_pos.mpr hτ
  have hq1 := sqrt_le_one.mpr hu
  have hq2 : t-s ≤ √(t-s) := by nlinarith [sq_sqrt hτ.le]
  have hp := P.lip ht hs hst.le
  have hx : (z-P.A)/2 ≤ X (t-s) (P.W t s z) := by
    unfold X W
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [(abs_le.mp hp).1,mul_le_mul_of_nonneg_left hq2 hA,
      mul_le_mul_of_nonneg_left hq1 hz]
  let e := exp (-z)
  have he : 0 < e := exp_pos _
  have he1 : e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hw : |P.W t s z| * e ≤ P.A+1 := by
    have hw' : |P.W t s z| ≤ z + P.A := by
      unfold W
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hz]
      exact add_le_add le_rfl (hp.trans (mul_le_of_le_one_right hA hu))
    refine (mul_le_mul_of_nonneg_right hw' he.le).trans ?_
    rw [add_mul]
    have hze : z*e ≤ 1 := by
      unfold e
      rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp z]
    linarith [mul_le_of_le_one_right hA he1]
  have hexp : exp 9 * exp (-6*X (t-s) (P.W t s z)) ≤ e * (e * (P.E * e)) := by
    unfold e E
    simp only [← exp_add,exp_le_exp]
    linarith
  have hy := (tail_decay (X (t-s) (P.W t s z))).trans hexp
  change |P.Y t s z| ≤ _ at hy
  have hyy : |P.Y t s z| ≤ P.E * e := hy.trans ((mul_le_of_le_one_left
    (by positivity) he1).trans (mul_le_of_le_one_left (by positivity) he1))
  have hj : |P.Z t s z| ≤ e * (P.L * e) := by
    unfold Z J
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hq]
    refine (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg (P.W t s z)))
      (mul_le_mul hq1 ((Q_decay _).trans hexp) (abs_nonneg _) zero_le_one)).trans ?_
    rw [← mul_assoc,one_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right hw (by positivity))
      (mul_le_of_le_one_left (by positivity) he1)).trans ?_
    unfold L
    exact le_of_eq (by ring)
  have hjj := hj.trans (mul_le_of_le_one_left (by positivity) he1)
  have hN : P.L ≤ P.N := by unfold N; nlinarith
  have hN' : P.E ≤ P.N := by unfold N; nlinarith
  refine ⟨?_,hjj.trans (mul_le_mul_of_nonneg_right hN he.le),
    hyy.trans (mul_le_mul_of_nonneg_right hN' he.le),?_⟩
  · unfold R G
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hτ,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    refine (add_le_add (mul_le_mul hu hyy (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ |P.W t s z|/2))).trans ?_
    rw [← mul_assoc (|P.W t s z|/2),div_mul_eq_mul_div]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show |P.W t s z| * e / 2 ≤ P.A+2 by linarith) (by positivity : 0 ≤ P.L * e))).trans ?_
    unfold N
    exact le_of_eq (by unfold e; ring)
  · unfold T
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add hyy (mul_le_mul (P.ba t ⟨by linarith [ht.1],ht.2⟩)
      hjj (abs_nonneg _) hA)).trans ?_
    unfold N e
    nlinarith [mul_nonneg hL (exp_pos (-z)).le]

def regular (z : ℝ) (hz : 0 ≤ z) : Volterra (fun t s => P.T t s z) := by
  refine ⟨fun _ => P.N,?_,?_,?_,integrableOn_const (by simp)⟩
  · unfold Function.uncurry T Y Z J F W X
    fun_prop
  · intro u hu
    simp only [T,Y,Z,J,F,W,X,sub_sub_cancel]
    have hs := sqrt_pos.2 hu.1
    exact Continuous.continuousOn (by fun_prop (disch := positivity))
  · intro t ht u hu
    have h := P.decay ht (s := t-u) (by linarith [ht.1,hu.2])
      (by linarith [hu.1]) (by simpa using hu.2) hz
    exact h.2.2.2.trans (mul_le_of_le_one_right P.nonnegN
      (exp_le_one_iff.mpr (neg_nonpos.mpr hz)))

end SingleControl.Pulse.Heat.Drift
