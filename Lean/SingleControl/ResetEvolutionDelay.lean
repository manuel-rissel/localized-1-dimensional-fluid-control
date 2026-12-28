module
public import SingleControl.ResetEvolutionCompact
public import Boundary.WorkIdentity
public import Boundary.PositiveCurl

/-! # An initial free delay for bounded incoming velocities -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) b)

def curlConstant (dom : Domain Ω Γ) := ‖val Ω‖ * ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖

theorem work_bound (dom : Domain Ω Γ) (hν : 0 < ν) (u : X Ω) (f : H Ω) :
    2 * ⟪val Ω u,f⟫_ℝ ≤ ν * ‖curl Ω u‖^2 + ν⁻¹ * curlConstant dom ^ 2 * ‖f‖^2 := by
  let L := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hr : ‖u‖ ≤ ‖L‖ * ‖curl Ω u‖ := by
    have h := L.le_opNorm (curl Ω u)
    rwa [show L (curl Ω u) = u from reconstruction_curl dom.curl_bijective u] at h
  have hv : ‖val Ω u‖ ≤ curlConstant dom * ‖curl Ω u‖ := by
    rw [curlConstant,mul_assoc]
    exact ((val Ω).le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg (val Ω)))
  have h := (real_inner_le_norm _ f).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  apply le_of_mul_le_mul_left _ hν
  rw [mul_add,← mul_assoc ν (ν⁻¹ * _),← mul_assoc ν ν⁻¹,mul_inv_cancel₀ hν.ne']
  nlinarith only [mul_le_mul_of_nonneg_left h hν.le,
    sq_nonneg (ν * ‖curl Ω u‖ - curlConstant dom * ‖f‖)]

theorem kinetic_bound (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (hf : MemLp F 2 τ) (p : EnergyVelocity Ω ν b x F) :
    ν * (∫ t, ‖curl Ω (p.w t)‖^2 ∂τ) ≤
      ‖x‖^2 + ν⁻¹ * curlConstant dom ^ 2 * cost F 0 b := by
  have hu : MemLp p.U 2 τ := (p.energy.continuousLinearMap_comp (val Ω)).ae_eq p.agrees.symm
  have hi : Integrable (fun t => ⟪p.U t,F t⟫_ℝ) τ :=
    (hu.norm.integrable_mul hf.norm).mono'
      (hu.aestronglyMeasurable.inner hf.aestronglyMeasurable)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have hz : Integrable (fun t => ‖curl Ω (p.w t)‖^2) τ :=
    (p.energy.continuousLinearMap_comp (curl Ω)).integrable_norm_pow (by norm_num)
  have hj : Integrable (fun t => ‖F t‖^2) τ := hf.integrable_norm_pow (by norm_num)
  have h := integral_mono_ae (hi.const_mul 2)
    ((hz.const_mul ν).add (hj.const_mul (ν⁻¹ * curlConstant dom ^ 2))) (by
      filter_upwards [p.agrees] with t ht
      rw [ht]
      exact work_bound dom hν _ _)
  rw [integral_const_mul,integral_add' (hz.const_mul ν) (hj.const_mul _),
    integral_const_mul,integral_const_mul] at h
  have he := p.work dom hf b (right_mem_Icc.mpr hb.le)
  rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at he
  rw [cost,← integral_Icc_eq_integral_Ioo]
  linarith only [he,h,sq_nonneg ‖p.U b‖]

/-- The estimate starts at almost every time with a strong representative.
Integrating in the restart time avoids selecting a point where the energy
inequality and a bound on a chosen representative might fail to coincide. -/
theorem delayed_bound (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (hf : MemLp F 2 τ) (p : EnergyVelocity Ω ν b x F) (v : X Ω) (hv : val Ω v = p.U b) :
    ‖curl Ω v‖^2 ≤
      ((‖x‖^2 + ν⁻¹ * curlConstant dom ^ 2 * cost F 0 b)/ν) / b + ν⁻¹ * cost F 0 b := by
  have hz : Integrable (fun t => ‖curl Ω (p.w t)‖^2) τ :=
    (p.energy.continuousLinearMap_comp (curl Ω)).integrable_norm_pow (by norm_num)
  have he : ∀ᵐ t ∂τ, ‖curl Ω v‖^2 - ν⁻¹ * cost F 0 b ≤ ‖curl Ω (p.w t)‖^2 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self p.agrees] with t ht hag
    obtain ⟨u,hu,_,⟨r⟩⟩ := p.after dom (dom.strong_evolution hν) hf
      (Ioo_subset_Ico_self ht) (p.w t) hag.symm
    have hd := sub_pos.mpr ht.2
    have hm := Planar.Interior.Passage.shift_force ht.1.le ht.2.le le_rfl hf
    have h₀ := r.value 0 (left_mem_Icc.mpr hd.le) (p.w t) (hag.symm.trans u.initial.symm)
    have h₁ := r.value (b-t) (right_mem_Icc.mpr hd.le) v (by simpa only [hu,add_sub_cancel] using hv)
    have h := terminal_energy dom hν hm r (left_mem_Icc.mpr hd.le)
    rw [← h₀,← h₁,integral_Ioc_eq_integral_Ioo] at h
    have hcost : cost (fun s => F (t+s)) 0 (b-t) ≤ cost F 0 b := by
      rw [cost_shift F t hd.le,add_zero,add_sub_cancel]
      exact cost_mono (Ioo_subset_Ioo_left ht.1.le) hf
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hcost (by positivity)) _))
  have h := integral_mono_ae (integrable_const _) hz he
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hb.le,smul_eq_mul] at h
  rw [← sub_le_iff_le_add,le_div_iff₀ hb,mul_comm,le_div_iff₀ hν,mul_comm]
  exact (mul_le_mul_of_nonneg_left h hν.le).trans (kinetic_bound dom hν hb hf p)

end SingleControl.Reset
