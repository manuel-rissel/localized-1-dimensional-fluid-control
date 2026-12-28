module
public import SingleControl.ConeScript

/-! # Duality of free half-line heat with the reflected kernel -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Dirichlet

variable {t s x p : ℝ} {f : ℝ → ℝ}

/-- Reflected transition density, with source y, target x, wall p,
standard deviation s. -/
def D (p s y x : ℝ) :=
  density ((x-y)/s) / s * survive (-p) s y x

theorem D_measurable (p s : ℝ) : Measurable (Function.uncurry (D p s)) := by
  exact ((density_continuous.measurable.comp
    ((measurable_snd.sub measurable_fst).div_const s)).div_const s).mul
      (survive_measurable measurable_fst measurable_snd _ _)

theorem D_zero_left (s x : ℝ) {y : ℝ} (h : y ≤ p) : D p s y x = 0 := by
  have hh : ¬ 0 < y + -p := by linarith
  simp [D,survive,hh]

theorem D_zero_right (s y : ℝ) (h : x ≤ p) : D p s y x = 0 := by
  have hh : ¬ 0 < x + -p := by linarith
  simp [D,survive,hh]

theorem D_formula (ht : 0 < t) (hx : p < x) {y : ℝ} (hy : p < y) :
    D p (Kernel.radius t) y x = Kernel.K t (x-y) - Kernel.K t (x-(2*p-y)) := by
  have he := reflected_density (b := -p) (Kernel.radius_pos ht)
    (show 0 < y + -p by linarith) (show 0 < x + -p by linarith)
  rw [show -2 * -p - y = 2*p-y by ring] at he
  rw [D,div_mul_eq_mul_div,he,sub_div]
  rfl

theorem evolve_eq (hs : 0 < s) (p y : ℝ) (G : ℝ → ℝ) :
    evolve (-p) s G y = ∫ x, D p s y x * G x := by
  let g (x : ℝ) := D p s y x * G x
  have h := Measure.integral_comp_mul_left (fun x => g (y+x)) s
  rw [integral_add_left_eq_self,abs_of_pos (inv_pos.mpr hs),smul_eq_mul] at h
  have hh : (∫ x, D p s y x * G x) = s * ∫ x, g (y+s*x) := by
    rw [h,mul_inv_cancel_left₀ hs.ne']
  rw [hh,← integral_const_mul,evolve]
  apply integral_congr_ae
  filter_upwards with z
  dsimp [g,D]
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hs.ne']
  field_simp

/-- Translation of an integrable function is integrable. -/
theorem shifted (hf : Integrable f) (p : ℝ) : Integrable (fun y => f (p+y)) :=
  (show MeasurePreserving (fun y => p+y) volume volume from
    ⟨measurable_const.add measurable_id,Measure.IsAddLeftInvariant.map_add_left_eq_self p⟩).integrable_comp_of_integrable hf

theorem odd_integrable (hf : Integrable f) : Integrable (Kernel.odd f) := by
  have hn : Integrable (fun y => f (-y)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf
  rw [← integrableOn_univ,← Iio_union_Ici (a := (0:ℝ))]
  apply IntegrableOn.union
  · exact hn.neg.integrableOn.congr_fun
      (fun x hx => by simp [Kernel.odd,hx.out.not_ge]) measurableSet_Iio
  · exact hf.integrableOn.congr_fun
      (fun x hx => (Kernel.odd_of_nonneg f hx.out).symm) measurableSet_Ici

theorem K_integrable (hf : Integrable f) (t x : ℝ) :
    Integrable (fun y => f y * Kernel.K t (x-y)) := by
  apply (hf.abs.mul_const (Kernel.C / Kernel.radius t)).mono'
    (hf.aemeasurable.mul ((Kernel.measurable_K t).comp
      (measurable_const.sub measurable_id)).aemeasurable).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (Kernel.K_bound _ _) (abs_nonneg _)


/-- The heat step constructed by odd extension equals the forward action
of the reflected transition kernel. -/
theorem heatStep_eq (hf : Integrable f) (p : ℝ) (ht : 0 < t) (x : ℝ) :
    heatStep p t f x = ∫ y, f y * D p (Kernel.radius t) y x := by
  by_cases hx : p < x
  · let g := Kernel.odd (fun y => f (p+y))
    let h (y : ℝ) := g y * Kernel.K t (x-p-y)
    have hi : Integrable h := K_integrable (odd_integrable (shifted hf p)) _ _
    have hn : Integrable (fun y => h (-y)) :=
      (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
    have he : heatStep p t f x = ∫ y, h y := by
      rw [heatStep,physical,ite_eq_left hx,Kernel.response_eq _ ht]
      rfl
    have hs := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
      hi.integrableOn hi.integrableOn
    have hm := integral_comp_neg_Ioi 0 h
    rw [neg_zero] at hm
    rw [he,← hs,← hm,← integral_add hn.integrableOn hi.integrableOn,
      ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (fun y => f y * D p (Kernel.radius t) y x) p]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy),D_formula ht hx
        (lt_add_of_pos_right _ hy)]
      simp only [h,g,Kernel.odd,ite_eq_left hy.le,ite_eq_right (neg_neg_of_pos hy).not_ge,
        neg_neg,show x-p- -y = x-(2*p-(p+y)) by ring,show x-p-y = x-(p+y) by ring]
      ring
    · rw [indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy),
        D_zero_left _ _ (add_le_of_nonpos_right (not_lt.mp hy)),mul_zero]
  · simp [heatStep,physical,hx,D_zero_right _ _ (not_lt.mp hx)]

theorem D_affine (p y z : ℝ) (hs : 0 < s) :
    D p s y (y+s*z) = density z / s * survive (-p) s y (y+s*z) := by
  rw [D,add_sub_cancel_left,mul_div_cancel_left₀ _ hs.ne']


end Dirichlet
end SingleControl.Cone
