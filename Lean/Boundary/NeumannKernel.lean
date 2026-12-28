module

public import Boundary.Cauchy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic Neumann kernel

For strictly positive height, differentiating in any direction is
justified by an integrable multiple of the unsigned flux. No bounds on
the boundary coordinate are needed for this differentiation.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane

open Set MeasureTheory Filter Spatial
open scoped Topology

theorem flux_continuous : Continuous flux :=
  GatePair.P₁_smooth.continuous.fst.sub (GatePair.P₂_smooth.continuous.fst.div_const _)

def gates := Ioo (1:ℝ) 2 ∪ Ioo (3:ℝ) 4

lemma off_gates {y : ℝ} (hy : y ∉ gates) : flux y = 0 :=
  flux_zero (fun hi => hy (Or.inl hi)) (fun ho => hy (Or.inr ho))

theorem flux_compact : HasCompactSupport flux := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (1:ℝ)) (b := 4))
  intro y hy
  by_cases h : y ∈ gates
  · rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> constructor <;> linarith
  exact (hy (off_gates h)).elim

theorem flux_integrable : Integrable flux :=
  flux_continuous.integrable_of_hasCompactSupport flux_compact

theorem zero_mass : (∫ y, flux y) = 0 := by
  have hf : Integrable (fun y => (GatePair.P₁ y).1) :=
    GatePair.g_integrable.sub GatePair.f_integrable
  have hg : Integrable (fun y => (GatePair.P₂ y).1) :=
    GatePair.P₂_smooth.continuous.fst.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (fun y hy => GatePair.P₂_localized (subset_tsupport _ (fun h => hy (congrArg Prod.fst h)))))
  unfold flux
  rw [integral_sub hf (hg.div_const _), integral_div, GatePair.P₁_flux, GatePair.P₂_flux]
  norm_num

def kernel (s : ℝ → ℝ) (a b y : ℝ) :=
  (-flux y / 2) * Real.log ((s y - a)^2 + b^2)

def slope (s : ℝ → ℝ) (a b u v y : ℝ) :=
  flux y * (((s y - a)*u - b*v) / ((s y - a)^2 + b^2))

lemma slope_deriv (s : ℝ → ℝ) (a b u v y t : ℝ) (h : 0 < b + t*v) :
    HasDerivAt (fun r => kernel s (a+r*u) (b+r*v) y)
      (slope s (a+t*u) (b+t*v) u v y) t := by
  have h₁ := (((hasDerivAt_id' t).mul_const u).const_add a).const_sub (s y)
  have h₂ := ((hasDerivAt_id' t).mul_const v).const_add b
  have hn : 0 < (s y - (a+t*u))^2 + (b+t*v)^2 := by positivity
  apply (((((h₁.pow 2).add (h₂.pow 2))).log hn.ne').const_mul (-flux y / 2)).congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply]
  unfold slope
  ring

lemma slope_bound (s : ℝ → ℝ) (a b u v y δ : ℝ) (hδ : 0 < δ) (h : δ ≤ b) :
    ‖slope s a b u v y‖ ≤ |flux y| * ((|u|+|v|) / δ) := by
  have hb := hδ.trans_le h
  have hn : 0 < (s y-a)^2+b^2 := by positivity
  unfold slope
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [div_le_div_iff₀ hn hδ]
  have hx : |s y-a| * δ ≤ (s y-a)^2+b^2 := by
    nlinarith [sq_nonneg (|s y-a| - b),sq_abs (s y-a),
      mul_le_mul_of_nonneg_left h (abs_nonneg (s y-a))]
  have hy : |b| * δ ≤ (s y-a)^2+b^2 := by
    rw [abs_of_pos hb]
    nlinarith [sq_nonneg (s y-a)]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hδ.le).trans
  rw [abs_mul,abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg u),
    mul_le_mul_of_nonneg_left hy (abs_nonneg v)]

theorem integral_deriv {s : ℝ → ℝ} (hs : Measurable s) {a b : ℝ} (hb : 0 < b)
    (hi : Integrable (kernel s a b)) (u v : ℝ) :
    Integrable (slope s a b u v) ∧
    HasDerivAt (fun t => ∫ y, kernel s (a+t*u) (b+t*v) y) (∫ y, slope s a b u v y) 0 := by
  let F := fun t y => kernel s (a+t*u) (b+t*v) y
  let G := fun t y => slope s (a+t*u) (b+t*v) u v y
  have hδ : 0 < b/2 := half_pos hb
  have hN : {t : ℝ | b/2 < b+t*v} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
      (by simpa using half_lt_self hb)
  have hm := flux_continuous.measurable
  have hF (t : ℝ) : Measurable (F t) := by unfold F kernel; fun_prop
  have hG : Measurable (G 0) := by unfold G slope; fun_prop
  have hi₀ : Integrable (F 0) := by simpa [F] using hi
  have hk := flux_integrable.abs.mul_const ((|u|+|v|)/(b/2))
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hN (Eventually.of_forall (fun t => (hF t).aestronglyMeasurable))
    hi₀ hG.aestronglyMeasurable
    (Eventually.of_forall (fun y t ht => slope_bound s _ _ u v y _ hδ
      (show b/2 < b+t*v from ht).le)) hk
    (Eventually.of_forall (fun y t ht => slope_deriv s a b u v y t (hδ.trans ht)))
  simpa only [G,F,zero_mul,add_zero] using r


lemma flux_sign {s : ℝ → ℝ} {a : ℝ} (ho : Ordered s a) (y : ℝ) :
    0 ≤ flux y * (s y-a) := by
  by_cases hi : y ∈ Ioo (1:ℝ) 2
  · exact (mul_pos_of_neg_of_neg (GatePair.inlet_flux y hi).2.2
      (sub_neg.mpr (ho.1 y hi))).le
  by_cases hj : y ∈ Ioo (3:ℝ) 4
  · exact (mul_pos (GatePair.outlet_flux y hj).2.2 (sub_pos.mpr (ho.2 y hj))).le
  rw [flux_zero hi hj,zero_mul]

/-- At a wall label separating the gates, the horizontal derivative
increases when the height decreases. -/
theorem slope_mono {s : ℝ → ℝ} {a b d : ℝ} (hb : b ∈ Ioc (0:ℝ) d)
    (ho : Ordered s a) (y : ℝ) : slope s a d 1 0 y ≤ slope s a b 1 0 y := by
  simp only [slope,mul_one,mul_zero,sub_zero,← mul_div_assoc]
  have h := hb.1
  exact div_le_div_of_nonneg_left (flux_sign ho y) (by positivity)
    (add_le_add_right (pow_le_pow_left₀ h.le hb.2 2) _)

end LocalizedBoundary.HalfPlane
