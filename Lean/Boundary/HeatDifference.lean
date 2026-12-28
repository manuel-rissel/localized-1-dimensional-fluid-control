module
public import Boundary.HeatPath

/-!
# Dependence of the heat flow on a flux

The difference solves the same equation with the difference of the two
fluxes as load. Pairing against the gradient controls the error at every
time by the work accumulated up to that time.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.HeatPath
open Spatial Set MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω : Set Plane} {κ T : ℝ} {x : Scalar Ω} {F J : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem power_bound (hk : 0 < κ) (G f : H Ω) :
    2 * ⟪G,f - κ • G⟫_ℝ ≤ κ⁻¹ * ‖f‖^2 := by
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  apply le_of_mul_le_mul_left _ hk
  rw [← mul_assoc κ κ⁻¹,mul_inv_cancel₀ hk.ne']
  have h := sq_nonneg ‖κ • G - f‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hk.le,real_inner_smul_left] at h
  linarith only [h,sq_nonneg (κ * ‖G‖)]

theorem difference (p : HeatPath κ T x F) (q : HeatPath κ T x J) (hk : 0 < κ)
    (hf : MemLp F 2 τ) (hj : MemLp J 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖p.z t - q.z t‖^2 ≤ κ⁻¹ * ∫ s in Ioc (0:ℝ) t, ‖F s - J s‖^2 := by
  let A := fun s => F s - κ • p.G s
  let B := fun s => J s - κ • q.G s
  have ha : MemLp A 2 τ := hf.sub (p.dissipation.const_smul κ)
  have hb : MemLp B 2 τ := hj.sub (q.dissipation.const_smul κ)
  have hd := p.dissipation.sub q.dissipation
  have hg : ∀ᵐ s ∂τ, DirichletGraph ((p.z-q.z) s) ((p.G-q.G) s) := by
    filter_upwards [p.gradient,q.gradient] with s hp hq using hp.sub hq
  have he := (p.equation.sub q.equation ha hb).chain (p.continuous.sub q.continuous)
    (ha.sub hb) hd hg ht
  have hi : IntegrableOn (fun s => ⟪(p.G-q.G) s,(A-B) s⟫_ℝ) (Icc 0 T) := by
    refine (hd.norm.integrable_mul (ha.sub hb).norm).mono'
      (hd.aestronglyMeasurable.inner (ha.sub hb).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun s => norm_inner_le_norm _ _
  have hj' : IntegrableOn (fun s => ‖F s - J s‖^2) (Icc 0 T) :=
    (hf.sub hj).integrable_norm_pow (by norm_num)
  have sub : Ioc (0:ℝ) t ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [Pi.sub_apply,Pi.sub_apply,p.initial,q.initial,sub_self,norm_zero,
    zero_pow (by norm_num : 2 ≠ 0),sub_zero,intervalIntegral.integral_of_le ht.1] at he
  rw [he,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((hi.mono_set sub).const_mul 2) ((hj'.mono_set sub).const_mul κ⁻¹) ?_
  intro s
  have he' : (A-B) s = F s - J s - κ • (p.G-q.G) s := by
    simp only [A,B,Pi.sub_apply,smul_sub]
    abel
  change 2 * ⟪(p.G-q.G) s,(A-B) s⟫_ℝ ≤ κ⁻¹ * ‖F s - J s‖^2
  rw [he']
  exact power_bound hk _ _

end LocalizedBoundary.HeatPath
