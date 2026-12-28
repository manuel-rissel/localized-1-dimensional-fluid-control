module

public import SingleControl.PulseTriangle
public import SingleControl.PulseHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The heat potential along the moving wall

The kernel is evaluated at elapsed time t-s and displacement z + p(t) - p(s).
At the wall, its second time derivative is bounded by a constant times the
inverse square root of t-s.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Heat
open Set MeasureTheory Filter Topology Real

structure Drift where
  p : ℝ → ℝ
  a : ℝ → ℝ
  d : ℝ → ℝ
  dp : ∀ t, HasDerivAt p (a t) t
  da : ∀ t, HasDerivAt a (d t) t
  cd : Continuous d
  A : ℝ
  nn : 0 ≤ A
  ba : ∀ t ∈ Icc (-1:ℝ) 1, |a t| ≤ A
  bd : ∀ t ∈ Icc (-1:ℝ) 1, |d t| ≤ A

namespace Drift
variable (P : Drift)

@[fun_prop] lemma cp : Continuous P.p :=
  continuous_iff_continuousAt.2 fun t => (P.dp t).continuousAt

@[fun_prop] lemma ca : Continuous P.a :=
  continuous_iff_continuousAt.2 fun t => (P.da t).continuousAt

attribute [fun_prop] cd

lemma lip {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) :
    |P.p t - P.p s| ≤ P.A * (t-s) := by
  have hb : ∀ x ∈ Icc (-1:ℝ) 1, ‖deriv P.p x‖ ≤ P.A := by
    intro x hx
    rw [(P.dp x).deriv,Real.norm_eq_abs]
    exact P.ba x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using
    (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (P.dp x).differentiableAt) hb (x := s) (y := t)
      ⟨hs,hst.trans ht.2⟩ ⟨by linarith [ht.1],ht.2⟩

def W (t s z : ℝ) : ℝ := z + (P.p t - P.p s)
def R (t s z : ℝ) : ℝ := G (t-s) (P.W t s z)
def Z (t s z : ℝ) : ℝ := J (t-s) (P.W t s z)
def Y (t s z : ℝ) : ℝ := F (t-s) (P.W t s z)
def T (t s z : ℝ) : ℝ := P.Y t s z + P.a t * P.Z t s z
def D (t s : ℝ) : ℝ :=
  Q (X (t-s) (P.W t s 0)) * ((P.W t s 0/(4*(t-s)) - P.a t)/√(t-s)) +
    P.d t * P.Z t s 0 + P.a t ^ 2 * P.Y t s 0

section
variable {s t : ℝ}

lemma Rz (hst : s < t) (z : ℝ) : HasDerivAt (P.R t s) (P.Z t s z) z := by
  refine (diffG (hasDerivAt_const z (t-s)) ((hasDerivAt_id' z).add_const (P.p t-P.p s))
    (sub_pos.mpr hst)).congr_deriv ?_
  simp [Z,W]

lemma Zz (hst : s < t) (z : ℝ) : HasDerivAt (P.Z t s) (P.Y t s z) z := by
  refine (diffJ (hasDerivAt_const z (t-s)) ((hasDerivAt_id' z).add_const (P.p t-P.p s))
    (sub_pos.mpr hst)).congr_deriv ?_
  simp [Y,W]

lemma Rt (hst : s < t) (z : ℝ) :
    HasDerivAt (fun v => P.R v s z) (P.T t s z) t := by
  refine (diffG ((hasDerivAt_id' t).sub_const s)
    (((P.dp t).sub_const (P.p s)).const_add z) (sub_pos.mpr hst)).congr_deriv ?_
  simp [T,Z,Y,W]

lemma Tt (hst : s < t) :
    HasDerivAt (fun v => P.T v s 0) (P.D t s) t := by
  have hu := (hasDerivAt_id' t).sub_const s
  have hw := ((P.dp t).sub_const (P.p s)).const_add 0
  have hp := sub_pos.mpr hst
  refine ((diffF hu hw hp).fun_add ((P.da t).fun_mul (diffJ hu hw hp))).congr_deriv ?_
  simp only [D,Y,Z,W]
  ring

end

lemma measD : Measurable (Function.uncurry P.D) := by
  unfold Function.uncurry D Z Y J F W X
  fun_prop

lemma contD (u : ℝ) (hu : 0 < u) : Continuous (fun t => P.D t (t-u)) := by
  simp only [D,Z,Y,J,F,W,X,sub_sub_cancel]
  have hs := sqrt_pos.2 hu
  fun_prop (disch := positivity)

def B : ℝ := |∫ y, Q y| + 1
def C : ℝ := (P.A/4 + P.A) + P.A * (P.A*B + 1) + P.A^2 * B

lemma boundD {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : -1 ≤ s)
    (hst : s < t) (hτ : t-s ≤ 1) : |P.D t s| ≤ P.C / √(t-s) := by
  have hA := P.nn
  have hB : 0 ≤ B := by unfold B; positivity
  have hu := sub_pos.mpr hst
  have hsq := sqrt_pos.2 hu
  have hs1 : √(t-s) ≤ 1 := sqrt_le_one.mpr hτ
  have hw : |P.W t s 0| ≤ P.A * (t-s) := by
    simpa only [W,zero_add] using P.lip ht hs hst.le
  have hw' : |P.W t s 0| ≤ P.A := hw.trans (mul_le_of_le_one_right hA hτ)
  have hy : |P.Y t s 0| ≤ B :=
    (tail_bound _).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hz : |P.Z t s 0| ≤ P.A*B + 1 := by
    unfold Z J
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hw' hy (abs_nonneg _) hA
    · rw [abs_mul,abs_of_pos hsq]
      exact (mul_le_mul hs1 (Q_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have hh : |P.W t s 0/(4*(t-s)) - P.a t| ≤ P.A/4 + P.A := by
    refine (abs_sub _ _).trans (add_le_add ?_ (P.ba _ ht'))
    rw [abs_div, abs_of_pos (show 0 < 4*(t-s) by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold D C
  rw [add_div,add_div]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_div,abs_of_pos hsq]
    exact (mul_le_mul (Q_le _) (div_le_div_of_nonneg_right hh hsq.le)
      (by positivity) zero_le_one).trans_eq (one_mul _)
  · rw [abs_mul]
    exact (mul_le_mul (P.bd _ ht') hz (abs_nonneg _) hA).trans
      (le_div_self (by positivity) hsq hs1)
  · rw [abs_mul,abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (P.ba _ ht') 2) hy
      (abs_nonneg _) (sq_nonneg _)).trans (le_div_self (by positivity) hsq hs1)

def singular : Volterra P.D := by
  refine ⟨fun u => P.C / √u,P.measD,fun u hu => (P.contD u hu.1).continuousOn,?_,?_⟩
  · intro t ht u hu
    simpa only [sub_sub_cancel] using P.boundD ht
      (s := t-u) (by linarith [ht.1,hu.2]) (by linarith [hu.1]) (by simpa using hu.2)
  · have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1/2:ℝ)) (by norm_num)
    refine (Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mp h) P.C).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [sqrt_eq_rpow,rpow_neg hu.1.le,div_eq_mul_inv]

end Drift
end SingleControl.Pulse.Heat
