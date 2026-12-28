module

public import Boundary.Parametrization
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two regular Cayley coordinates on the closed half-plane

In the reciprocal coordinate multiply numerator and denominator by the
conjugate variable. The result extends through zero. Both rational maps
are then extended smoothly to the whole plane by adding a positive
correction to the squared denominator only below the real axis.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set Spatial Complex
open scoped ComplexConjugate

lemma closed_den {z : ℂ} (h : 0 ≤ z.im) : z + I ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [add_im,I_im,zero_im] at hi
  linarith

lemma boundary_norm {w : ℂ} (hw : ‖w‖ = 1) (a : ℝ) : ‖cayley w a‖ = 1 := by
  have hd := closed_den (z := a) (by simp)
  have he : ‖(a:ℂ)-I‖ = ‖(a:ℂ)+I‖ := by
    rw [← Complex.norm_conj ((a:ℂ)-I),map_sub,conj_ofReal,conj_I,sub_neg_eq_add]
  rw [cayley,norm_mul,hw,one_mul,norm_div,he,div_self (norm_ne_zero_iff.mpr hd)]

lemma boundary_inverse {w y : ℂ} (hw : ‖w‖ = 1) (hy : ‖y‖ = 1) (hn : w ≠ y) :
    cayley w (uncayley w y).re = y := by
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have hwy : w-y ≠ 0 := sub_ne_zero.mpr hn
  have hd : uncayley w y + I ≠ 0 := by
    rw [show uncayley w y + I = 2*I*w/(w-y) by unfold uncayley; field_simp; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hw₀) hwy
  have he : cayley w (uncayley w y) = y := by
    rw [cayley,← mul_div_assoc,div_eq_iff hd]
    unfold uncayley
    field_simp
    ring
  have hi : (uncayley w y).im = 0 := by
    generalize uncayley w y = z at *
    have hh := congrArg norm he
    rw [hy,cayley,norm_mul,hw,one_mul,norm_div,div_eq_iff (norm_ne_zero_iff.mpr hd),
      one_mul] at hh
    have hp := Complex.sq_norm_sub_sq_re (z+I)
    have hm := Complex.sq_norm_sub_sq_re (z-I)
    simp only [add_re,sub_re,add_im,sub_im,I_re,I_im,add_zero,sub_zero,hh] at hp hm
    linarith
  rw [show ((uncayley w y).re:ℂ) = uncayley w y by apply Complex.ext <;> simp [hi],he]

private theorem rational_extend {a b : ℂ → ℂ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hne : ∀ z : ℂ, 0 ≤ z.im → b z ≠ 0) :
    ∃ q : ℂ → ℂ, ContDiff ℝ 1 q ∧ ∀ z : ℂ, 0 ≤ z.im → q z = a z / b z := by
  let D (z : ℂ) := ‖b z‖^2 + Real.smoothTransition (-z.im)
  have hd : ContDiff ℝ 1 D :=
    (hb.norm_sq ℂ).add (Real.smoothTransition.contDiff.comp imCLM.contDiff.neg)
  have hp (z : ℂ) : 0 < D z := by
    rcases le_or_gt 0 z.im with hz|hz
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne _ hz)))
        (Real.smoothTransition.nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.smoothTransition.pos_of_pos (neg_pos.mpr hz))
  refine ⟨fun z => a z * conj (b z) * ((D z)⁻¹ : ℝ),
    (ha.mul (Complex.conjCLE.contDiff.comp hb)).mul
      (Complex.ofRealCLM.contDiff.comp (hd.inv fun z => (hp z).ne')), ?_⟩
  intro z hz
  simp only [div_eq_mul_inv,Complex.inv_def,mul_assoc,D,Real.smoothTransition.zero_of_nonpos
    (neg_nonpos.mpr hz),add_zero,Complex.normSq_eq_norm_sq]

theorem cayley_extend (w : ℂ) :
    ∃ q : ℂ → ℂ, ContDiff ℝ 1 q ∧ ∀ z : ℂ, 0 ≤ z.im → q z = cayley w z := by
  obtain ⟨q,hq,h⟩ := rational_extend (a := fun z => w * (z-I)) (b := fun z => z+I)
    (by fun_prop) (by fun_prop) (fun _ => closed_den)
  exact ⟨q,hq,fun z hz => (h z hz).trans (mul_div_assoc _ _ _)⟩

lemma invert_complex (k : ℝ) (z : Plane) :
    plane.symm (invertAt k z) = (k:ℂ) + (conj (plane.symm z))⁻¹ := by
  apply Complex.ext <;> simp [plane,invertAt,affine,inversion,Complex.inv_re,Complex.inv_im,
    Complex.normSq_apply,sq]

lemma shifted_closed (k : ℝ) (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ ((k:ℂ) + (conj z)⁻¹).im := by
  simp only [add_im,ofReal_im,zero_add,Complex.inv_im,conj_im,neg_neg]
  exact div_nonneg hz (normSq_nonneg _)

theorem reciprocal_cayley_extend (w : ℂ) (k : ℝ) :
    ∃ q : ℂ → ℂ, ContDiff ℝ 1 q ∧ ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 →
      q z = cayley w ((k:ℂ) + (conj z)⁻¹) := by
  let a := fun z : ℂ => w * (1 + ((k:ℂ)-I)*conj z)
  let b := fun z : ℂ => 1 + ((k:ℂ)+I)*conj z
  have he (z : ℂ) (hn : z ≠ 0) :
      b z = ((k:ℂ)+(conj z)⁻¹ + I) * conj z := by
    have hne : conj z ≠ 0 := by simpa using hn
    unfold b
    field_simp
    ring
  have hb (z : ℂ) (hz : 0 ≤ z.im) : b z ≠ 0 := by
    by_cases hn : z = 0
    · simp [b,hn]
    rw [he z hn]
    exact mul_ne_zero (closed_den (shifted_closed _ _ hz)) (by simpa using hn)
  have hc : ContDiff ℝ 1 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  obtain ⟨q,hq,h⟩ := rational_extend (a := a) (b := b)
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul hc)))
    (contDiff_const.add (contDiff_const.mul hc)) hb
  refine ⟨q,hq,fun z hz hn => ?_⟩
  have hne : conj z ≠ 0 := by simpa using hn
  have ha : a z = w * (((k:ℂ)+(conj z)⁻¹-I) * conj z) := by
    unfold a
    field_simp
    ring
  rw [h z hz,he z hn,ha,cayley,mul_div_assoc, mul_div_mul_right _ _ hne]

end LocalizedBoundary.HalfPlane
