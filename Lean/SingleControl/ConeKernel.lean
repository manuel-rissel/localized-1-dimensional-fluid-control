module
public import SingleControl.ConeGaussian
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Heat kernel on a stationary interval -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Kernel

def radius (t : ℝ) := √(2*t)
def K (t x : ℝ) := density (x/radius t) / radius t
def Kx (t x : ℝ) := -(x/radius t) * density (x/radius t) / radius t ^ 2
def Kxx (t x : ℝ) := ((x/radius t)^2 - 1) * density (x/radius t) / radius t ^ 3

theorem radius_pos {t : ℝ} (ht : 0 < t) : 0 < radius t := sqrt_pos.mpr (by positivity)

theorem radius_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt radius (1/radius t) t := by
  have h := ((hasDerivAt_id' t).const_mul 2).sqrt (by positivity)
  convert! h using 1
  unfold radius
  ring

theorem density_deriv (x : ℝ) : HasDerivAt density (-x*density x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul (-(1/2))).exp).div_const (√(π/(1/2)))
  convert! h using 1
  unfold density
  norm_num
  ring

theorem K_space (t x : ℝ) : HasDerivAt (K t) (Kx t x) x := by
  have h := ((density_deriv _).comp x ((hasDerivAt_id' x).div_const (radius t))).div_const
    (radius t)
  convert! h using 1
  unfold Kx
  simp only [div_eq_mul_inv]
  ring

theorem Kx_space (t x : ℝ) : HasDerivAt (Kx t) (Kxx t x) x := by
  have h := (hasDerivAt_id' x).div_const (radius t)
  have hh := (h.neg.mul ((density_deriv _).comp x h)).div_const (radius t ^ 2)
  convert! hh using 1
  unfold Kxx
  simp only [Function.comp_apply,Pi.neg_apply,div_eq_mul_inv]
  ring

theorem K_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => K s x) (Kxx t x) t := by
  have hp := radius_pos ht
  have h := (hasDerivAt_const t x).div (radius_deriv ht) hp.ne'
  have hh := ((density_deriv _).comp t h).div (radius_deriv ht) hp.ne'
  convert! hh using 1
  unfold Kxx
  simp only [Function.comp_apply,Pi.div_apply]
  field_simp
  ring

def C := 2 / √(π/(1/2))
theorem C_pos : 0 < C := by unfold C; positivity

theorem polynomial_bound (x : ℝ) : (x^2+1)*density x ≤ C := by
  unfold density C
  rw [← mul_div_assoc,neg_mul,exp_neg,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [div_le_iff₀ (exp_pos _)]
  linarith [Real.add_one_le_exp ((1/2)*x^2)]

theorem density_bound (x : ℝ) : |density x| ≤ C := by
  rw [abs_of_pos (density_pos x)]
  exact (le_mul_of_one_le_left (density_pos x).le
    (le_add_of_nonneg_left (sq_nonneg _))).trans (polynomial_bound x)

theorem K_bound (t x : ℝ) : |K t x| ≤ C / radius t := by
  rw [K,abs_div,abs_of_nonneg (show 0 ≤ radius t from sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (density_bound _) (sqrt_nonneg _)

theorem Kx_bound (t x : ℝ) : |Kx t x| ≤ C / radius t^2 := by
  rw [Kx,abs_div,abs_of_nonneg (sq_nonneg (radius t)),abs_mul,abs_neg,abs_of_pos (density_pos _)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right ?_ (density_pos _).le).trans (polynomial_bound _)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x/radius t - 1),sq_nonneg (x/radius t + 1)]

theorem Kxx_bound (t x : ℝ) : |Kxx t x| ≤ C / radius t^3 := by
  have h : 0 ≤ radius t ^ 3 := pow_nonneg (sqrt_nonneg _) _
  rw [Kxx,abs_div,abs_of_nonneg h,abs_mul,abs_of_pos (density_pos _)]
  apply div_le_div_of_nonneg_right _ h
  refine (mul_le_mul_of_nonneg_right ?_ (density_pos _).le).trans (polynomial_bound _)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_one])


variable {f : ℝ → ℝ} {t x : ℝ}

/-- Differentiate convolution against any integrable initial datum. -/
theorem kernel_deriv {H J : ℝ → ℝ → ℝ} {s : Set ℝ} {B D : ℝ}
    (hf : Integrable f) (hs : s ∈ 𝓝 t)
    (hh : ∀ t, Measurable (H t)) (hj : Measurable (J t))
    (hb : ∀ y, |H t y| ≤ B) (hd : ∀ u ∈ s, ∀ y, |J u y| ≤ D)
    (hder : ∀ u ∈ s, ∀ y, HasDerivAt (fun v => H v y) (J u y) u) :
    HasDerivAt (fun u => ∫ y, f y * H u y) (∫ y, f y * J t y) t := by
  have hi : Integrable (fun y => f y * H t y) := by
    apply (hf.abs.mul_const B).mono' (hf.aemeasurable.mul (hh t).aemeasurable).aestronglyMeasurable
    filter_upwards with y
    simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => f y * H u y) (F' := fun u y => f y * J u y) hs
    (Eventually.of_forall fun u => (hf.aemeasurable.mul
      (hh u).aemeasurable).aestronglyMeasurable) hi
    (hf.aemeasurable.mul hj.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun y u hu => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hd u hu y) (abs_nonneg _))
    (hf.abs.mul_const D) (Eventually.of_forall fun y u hu => (hder u hu y).const_mul (f y))
  exact h.2

def convolve (f : ℝ → ℝ) (t x : ℝ) := ∫ y, f y * K t (x-y)
def gradient (f : ℝ → ℝ) (t x : ℝ) := ∫ y, f y * Kx t (x-y)
def laplace (f : ℝ → ℝ) (t x : ℝ) := ∫ y, f y * Kxx t (x-y)

theorem measurable_K (t : ℝ) : Measurable (K t) :=
  (density_continuous.measurable.comp (measurable_id.div_const _)).div_const _

theorem measurable_Kx (t : ℝ) : Measurable (Kx t) := by
  unfold Kx
  exact ((measurable_id.div_const _).neg.mul
    (density_continuous.measurable.comp (measurable_id.div_const _))).div_const _

theorem measurable_Kxx (t : ℝ) : Measurable (Kxx t) := by
  unfold Kxx
  exact ((((measurable_id.div_const _).pow_const 2).sub measurable_const).mul
    (density_continuous.measurable.comp (measurable_id.div_const _))).div_const _

theorem convolve_space (hf : Integrable f) (t x : ℝ) :
    HasDerivAt (convolve f t) (gradient f t x) x := by
  refine kernel_deriv (H := fun x y => K t (x-y)) (J := fun x y => Kx t (x-y))
    hf univ_mem (fun _ => (measurable_K _).comp (by fun_prop))
    ((measurable_Kx _).comp (by fun_prop)) (fun _ => K_bound _ _)
    (fun _ _ _ => Kx_bound _ _) ?_
  intro u _ y
  simpa only [mul_one] using! (K_space t _).comp u ((hasDerivAt_id' u).sub_const y)

theorem gradient_space (hf : Integrable f) (t x : ℝ) :
    HasDerivAt (gradient f t) (laplace f t x) x := by
  refine kernel_deriv (H := fun x y => Kx t (x-y)) (J := fun x y => Kxx t (x-y))
    hf univ_mem (fun _ => (measurable_Kx _).comp (by fun_prop))
    ((measurable_Kxx _).comp (by fun_prop)) (fun _ => Kx_bound _ _)
    (fun _ _ _ => Kxx_bound _ _) ?_
  intro u _ y
  simpa only [mul_one] using! (Kx_space t _).comp u ((hasDerivAt_id' u).sub_const y)

theorem convolve_time (hf : Integrable f) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u => convolve f u x) (laplace f t x) t := by
  refine kernel_deriv (H := fun u y => K u (x-y)) (J := fun u y => Kxx u (x-y))
    hf (Ioi_mem_nhds (half_lt_self ht)) (fun _ => (measurable_K _).comp (by fun_prop))
    ((measurable_Kxx _).comp (by fun_prop)) (fun _ => K_bound _ _)
    (D := C / radius (t/2)^3) ?_ (fun _ hu _ => K_time ((half_pos ht).trans hu) _)
  intro u hu y
  refine (Kxx_bound _ _).trans (div_le_div_of_nonneg_left C_pos.le
    (pow_pos (radius_pos (half_pos ht)) _) (pow_le_pow_left₀ (radius_pos (half_pos ht)).le ?_ _))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_lt hu) (by norm_num))


end Kernel
end SingleControl.Cone
