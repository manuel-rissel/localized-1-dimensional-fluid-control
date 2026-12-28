module
public import SingleControl.ConeDirichlet

/-! # Integrability and duality for successive cuts -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Real SingleControl.Pulse
open scoped Topology ENNReal unitInterval
set_option maxHeartbeats 720000


namespace Dirichlet

/-- A measurable density with finite mass and finite absolute first moment. -/
structure FiniteMass (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f
  first : Integrable (fun y => |f y| * |y|)

variable {f G : ℝ → ℝ} {t s A : ℝ}

theorem FiniteMass.bound (hf : FiniteMass f) (A : ℝ) :
    Integrable (fun y => |f y| * A * (mass₁ + (|y|+1))) := by
  have hi := ((hf.integrable.abs.mul_const mass₁).add
    (hf.first.add hf.integrable.abs)).mul_const A
  convert hi using 1
  ext y
  simp only [Pi.add_apply]
  ring

theorem dual_bound (p y z : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (hA : 0 ≤ A) (hG : ∀ x, |G x| ≤ A * (|x|+1)) :
    ‖f y * D p s y (y+s*z) * G (y+s*z)‖ ≤
      |f y| * A / s * (density z * (|z|+(|y|+1))) := by
  obtain ⟨hn,hu⟩ := survive_bounds (-p) s y (y+s*z)
  have hd := div_nonneg (density_pos z).le hs.le
  rw [D_affine _ _ _ hs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (mul_nonneg hd hn)]
  have hv : |y+s*z|+1 ≤ |z| + (|y|+1) := by
    have h := abs_add_le y (s*z)
    rw [abs_mul,abs_of_pos hs] at h
    linarith [mul_le_of_le_one_left (abs_nonneg z) hs']
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd hu) (abs_nonneg _))
    ((hG _).trans (mul_le_mul_of_nonneg_left hv hA)) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) hd)).trans_eq ?_
  ring

/-- Fubini's integrability condition for a finite-moment incoming
profile paired with an observable of at most linear growth. -/
theorem dual_integrable (p : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (hf : FiniteMass f) (hm : Measurable G) (hA : 0 ≤ A)
    (hG : ∀ x, |G x| ≤ A * (|x|+1)) :
    Integrable (Function.uncurry (fun y x => f y * D p s y x * G x))
      (volume.prod volume) := by
  let H := fun y x => f y * D p s y x * G x
  have hH : Measurable (Function.uncurry H) :=
    ((hf.measurable.comp measurable_fst).mul (D_measurable p s)).mul (hm.comp measurable_snd)
  have hshift (y : ℝ) : Integrable (fun z => H y (y+s*z)) := by
    apply ((envelope (|y|+1)).const_mul (|f y| * A / s)).mono'
    · exact (hH.comp (show Measurable (fun z => (y,y+s*z)) by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => dual_bound p y z hs hs' hA hG
  have hi (y : ℝ) : Integrable (H y) := by
    have hme : Measurable (H y) := hH.comp (measurable_const.prodMk measurable_id)
    have hpres : MeasurePreserving (fun x => y+x) volume volume :=
      ⟨measurable_const.add measurable_id,Measure.IsAddLeftInvariant.map_add_left_eq_self y⟩
    exact (hpres.integrable_comp hme.aestronglyMeasurable).mp
      ((integrable_comp_mul_left_iff _ hs.ne').mp (hshift y))
  refine (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi,?_⟩
  apply (hf.bound A).mono' hH.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
  filter_upwards with y
  change ‖∫ x, ‖H y x‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have h := Measure.integral_comp_mul_left (fun x => ‖H y (y+x)‖) s
  have h₀ := integral_add_left_eq_self (μ := volume) (fun x => ‖H y x‖) y
  rw [h₀,abs_of_pos (inv_pos.mpr hs),smul_eq_mul,← div_eq_inv_mul] at h
  have hb := integral_mono (hshift y).norm
    ((envelope (|y|+1)).const_mul (|f y| * A / s))
    (fun z => dual_bound p y z hs hs' hA hG)
  rw [h,integral_const_mul,envelope_mass,div_mul_eq_mul_div] at hb
  exact (div_le_div_iff_of_pos_right hs).mp hb


theorem weighted_heat (p : ℝ) (ht : 0 < t) (hs : Kernel.radius t ≤ 1)
    (hf : FiniteMass f) (hm : Measurable G) (hA : 0 ≤ A)
    (hG : ∀ x, |G x| ≤ A * (|x|+1)) :
    Integrable (fun x => heatStep p t f x * G x) := by
  have h := (dual_integrable p (Kernel.radius_pos ht) hs hf hm hA hG).integral_prod_right
  simp only [Function.uncurry_apply_pair,integral_mul_const,← heatStep_eq hf.integrable p ht] at h
  exact h

theorem dual (p : ℝ) (ht : 0 < t) (hs : Kernel.radius t ≤ 1)
    (hf : FiniteMass f) (hm : Measurable G) (hA : 0 ≤ A)
    (hG : ∀ x, |G x| ≤ A * (|x|+1)) :
    (∫ x, heatStep p t f x * G x) =
      ∫ y, f y * evolve (-p) (Kernel.radius t) G y := by
  have h := integral_integral_swap (f := fun x y =>
    f y * D p (Kernel.radius t) y x * G x)
    (dual_integrable p (Kernel.radius_pos ht) hs hf hm hA hG).swap
  simp only [heatStep_eq hf.integrable p ht,evolve_eq (Kernel.radius_pos ht)]
  simp only [integral_mul_const] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_assoc _ _ _)

/-- The class needed for duality is preserved by a free interval. -/
theorem FiniteMass.heat (hf : FiniteMass f) (p : ℝ) (ht : 0 < t)
    (hs : Kernel.radius t ≤ 1) : FiniteMass (heatStep p t f) := by
  constructor
  · rw [funext (heatStep_eq hf.integrable p ht)]
    exact (((hf.measurable.comp measurable_fst).mul
      (D_measurable p (Kernel.radius t))).stronglyMeasurable.integral_prod_left).measurable
  · simpa using weighted_heat p ht hs hf (measurable_const (a := (1:ℝ))) zero_le_one
      (fun x => by simp)
  · simpa only [id_eq,abs_mul] using (weighted_heat p ht hs hf measurable_id zero_le_one
      (fun x => by simp)).abs

theorem FiniteMass.cut (hf : FiniteMass f) (a b : ℝ) :
    FiniteMass (Change.cut a b f) := by
  have hm : Measurable (Change.cut a b f) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) hf.measurable measurable_const
  have hle (x : ℝ) : |Change.cut a b f x| ≤ |f x| := by
    unfold Change.cut
    split
    · exact le_rfl
    · simp
  refine ⟨hm,hf.integrable.mono hm.aestronglyMeasurable ?_,
    hf.first.mono' ((hm.norm.mul measurable_id.norm).aestronglyMeasurable) ?_⟩
  · exact Eventually.of_forall fun x => hle x
  · filter_upwards with x
    change ‖|Change.cut a b f x| * |x|‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hle _) (abs_nonneg _)


end Dirichlet
end SingleControl.Cone
