module

public import Planar.ArcProof.Chart
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Normalizing the two spatial densities

Each arclength integral is transported separately. The Jacobians are the
two actual lengths and the first moment is the physical average of λ.
No relation between the two densities is used.
-/
@[expose] public noncomputable section
namespace Planar.ArcControl
open Set MeasureTheory LocalizedBoundary
open scoped ContDiff
variable {Ω Γ : Set Spatial.Plane}

namespace Arcs
variable (c : Arcs Ω Γ)

theorem inlet_smooth : ContDiff ℝ ∞ c.inletPos :=
  contDiff_const.mul (contDiff_id.sub contDiff_const)

theorem outlet_smooth : ContDiff ℝ ∞ c.outletPos :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem inlet_iff {y : ℝ} : c.inletPos y ∈ Ioo 0 c.L ↔ y ∈ Ioo (1:ℝ) 2 := by
  unfold inletPos
  rw [mem_Ioo,mem_Ioo,mul_pos_iff_of_pos_left c.pos,mul_lt_iff_lt_one_right c.pos]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem outlet_iff {y : ℝ} : c.outletPos y ∈ Ioo c.d c.e ↔ y ∈ Ioo (3:ℝ) 4 := by
  have h := sub_pos.mpr c.length_pos
  unfold outletPos
  rw [mem_Ioo,mem_Ioo,lt_add_iff_pos_right,mul_pos_iff_of_pos_left h,
    ← lt_sub_iff_add_lt',mul_lt_iff_lt_one_right h]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem label_inlet (y : ℝ) : Wall.label c.L (c.inletPos y) = y := by
  unfold Wall.label inletPos
  rw [mul_div_cancel_left₀ _ c.pos.ne']
  ring

end Arcs

namespace Densities
variable {c : Arcs Ω Γ} (p : Densities c)

theorem integral_affine (F : ℝ → ℝ) (b r : ℝ) {m : ℝ} (hm : 0 < m) :
    (∫ y, m * F (b + m*(y-r))) = ∫ z, F z := by
  rw [integral_const_mul,integral_sub_right_eq_self (fun z => F (b+m*z)) r,
    Measure.integral_comp_mul_left (fun z => F (b+z)),integral_add_left_eq_self,
    abs_of_pos (inv_pos.mpr hm),smul_eq_mul,mul_inv_cancel_left₀ hm.ne']

/-- Inlet and outlet in the normalized label coordinate. -/
@[instance_reducible] def gates : GatePair where
  f y := c.L * p.u (c.inletPos y)
  g y := (c.e-c.d) * p.v (c.outletPos y)
  f_smooth := contDiff_const.mul (p.smooth_u.comp c.inlet_smooth)
  g_smooth := contDiff_const.mul (p.smooth_v.comp c.outlet_smooth)
  f_pos _ hy := mul_pos c.pos (p.in_pos _ (c.inlet_iff.mpr hy))
  g_pos _ hy := mul_pos (sub_pos.mpr c.length_pos) (p.out_pos _ (c.outlet_iff.mpr hy))
  f_off _ hy := by rw [p.in_off _ (mt c.inlet_iff.mp hy),mul_zero]
  g_off _ hy := by rw [p.out_off _ (mt c.outlet_iff.mp hy),mul_zero]
  f_mass := by
    simpa only [Arcs.inletPos,zero_add] using (integral_affine p.u 0 1 c.pos).trans p.mass_u
  g_mass := (integral_affine p.v c.d 3 (sub_pos.mpr c.length_pos)).trans p.mass_v

theorem inlet_integral (F : ℝ → ℝ) :
    (∫ y, F (c.inletPos y) * @GatePair.f p.gates y) = ∫ z, F z * p.u z := by
  have h := integral_affine (fun z => F z * p.u z) 0 1 c.pos
  simp only [zero_add] at h
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) h
  exact mul_left_comm _ _ _

theorem outlet_integral (F : ℝ → ℝ) :
    (∫ y, F (c.outletPos y) * @GatePair.g p.gates y) = ∫ z, F z * p.v z := by
  have h := integral_affine (fun z => F z * p.v z) c.d 3 (sub_pos.mpr c.length_pos)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) h
  exact mul_left_comm _ _ _

theorem average : @GatePair.meanLabel p.gates = Wall.average c.L p.u := by
  simpa only [GatePair.meanLabel,Wall.average,c.label_inlet] using
    p.inlet_integral (Wall.label c.L)

theorem compact_u : HasCompactSupport p.u :=
  HasCompactSupport.of_support_subset_isCompact (K := Icc 0 c.L) isCompact_Icc
    fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.in_off y h))

theorem compact_v : HasCompactSupport p.v :=
  HasCompactSupport.of_support_subset_isCompact (K := Icc c.d c.e) isCompact_Icc
    fun y hy => Ioo_subset_Icc_self (by_contra fun h => hy (p.out_off y h))

/-- Change variables in both supported pieces of a weak boundary pairing. -/
theorem integral_pair (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B) :
    (∫ y in Ioo (0:ℝ) 5, A (c.inletPos y) * @GatePair.f p.gates y +
      B (c.outletPos y) * @GatePair.g p.gates y) =
    ∫ z in region c, A z * p.u z + B z * p.v z := by
  let pair : GatePair := p.gates
  have hi : Integrable (fun y => A (c.inletPos y) * GatePair.f y) :=
    ((hA.comp c.inlet_smooth.continuous).mul GatePair.f_smooth.continuous
      ).integrable_of_hasCompactSupport GatePair.f_compact.mul_left
  have ho : Integrable (fun y => B (c.outletPos y) * GatePair.g y) :=
    ((hB.comp c.outlet_smooth.continuous).mul GatePair.g_smooth.continuous
      ).integrable_of_hasCompactSupport GatePair.g_compact.mul_left
  have hu : Integrable (fun z => A z * p.u z) :=
    (hA.mul p.smooth_u.continuous).integrable_of_hasCompactSupport p.compact_u.mul_left
  have hv : Integrable (fun z => B z * p.v z) :=
    (hB.mul p.smooth_v.continuous).integrable_of_hasCompactSupport p.compact_v.mul_left
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero,integral_add hi ho,integral_add hu hv,
    p.inlet_integral A,p.outlet_integral B]
  · intro z hz
    simp [p.in_off z (fun h => hz (Or.inl h)),p.out_off z (fun h => hz (Or.inr h))]
  · intro y hy
    have h₁ : y ∉ Ioo (1:ℝ) 2 := fun h => hy (by constructor <;> linarith [h.1,h.2])
    have h₂ : y ∉ Ioo (3:ℝ) 4 := fun h => hy (by constructor <;> linarith [h.1,h.2])
    simp [GatePair.f_off y h₁,GatePair.g_off y h₂]

end Densities
end Planar.ArcControl
