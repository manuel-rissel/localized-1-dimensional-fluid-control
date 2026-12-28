module
public import SingleControl.AppendixEstimatesDisc

/-! The fractional linear map through a prescribed point of the circle. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}
open Complex
variable {w y : ℂ}

theorem denominator (hw : ‖w‖ = 1) (h : y ≠ w) : uncayley w y + I ≠ 0 := by
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have hwy := sub_ne_zero.mpr h.symm
  rw [show uncayley w y + I = 2*I*w/(w-y) by unfold uncayley; field_simp; ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hw₀) hwy

theorem recover (hw : ‖w‖ = 1) (h : y ≠ w) : cayley w (uncayley w y) = y := by
  have hwy := sub_ne_zero.mpr h.symm
  rw [cayley,← mul_div_assoc,div_eq_iff (denominator hw h)]
  unfold uncayley
  field_simp
  ring

theorem circle (hw : ‖w‖ = 1) (h : y ≠ w) (hy : ‖y‖ = 1) :
    (uncayley w y).im = 0 := by
  have hd := denominator hw h
  have he := recover hw h
  generalize uncayley w y = z at *
  have hh := congrArg norm he
  rw [hy,cayley,norm_mul,hw,one_mul,norm_div,div_eq_iff (norm_ne_zero_iff.mpr hd),one_mul] at hh
  have hp := Complex.sq_norm_sub_sq_re (z+I)
  have hm := Complex.sq_norm_sub_sq_re (z-I)
  simp only [add_re,sub_re,add_im,sub_im,I_re,I_im,add_zero,sub_zero,hh] at hp hm
  linarith

theorem cayley_regular (hw : ‖w‖ = 1) (h : y ≠ w) :
    ContDiffAt ℝ ∞ (uncayley w) y ∧ Function.Injective (fderiv ℝ (uncayley w) y) := by
  have hd := denominator hw h
  have hwy := sub_ne_zero.mpr h.symm
  have hf : ContDiffAt ℝ ∞ (uncayley w) y := by unfold uncayley; simp only [div_eq_mul_inv]; fun_prop
  have hg : DifferentiableAt ℝ (cayley w) (uncayley w y) := by unfold cayley; simp only [div_eq_mul_inv]; fun_prop
  have hgf : cayley w ∘ uncayley w =ᶠ[𝓝 y] id :=
    (eventually_ne_nhds h).mono fun _ ht => recover hw ht
  have he := (hg.hasFDerivAt.comp y (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hgf.fderiv_eq,fderiv_id] at he
  refine ⟨hf,?_⟩
  exact Function.LeftInverse.injective (g := fderiv ℝ (cayley w) (uncayley w y))
    fun v => DFunLike.congr_fun he.symm v

theorem upper_bij (hw : ‖w‖ = 1) :
    BijOn (uncayley w) (ball 0 1) {z : ℂ | 0 < z.im} := by
  refine ⟨fun _ hx => (cayley_inverse hw hx).1,?_,?_⟩
  · intro x hx y hy he
    exact (cayley_inverse hw hx).2.symm.trans
      ((congrArg (cayley w) he).trans (cayley_inverse hw hy).2)
  intro z hz
  have hm := (cayley_bij hw).mapsTo hz
  have hi := cayley_inverse hw hm
  exact ⟨_,hm,(cayley_bij hw).injOn hi.1 hz hi.2⟩

end SingleControl.AppendixEstimates
