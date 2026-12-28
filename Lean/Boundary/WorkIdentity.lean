module
public import Boundary.ContinuousVelocity
public import Boundary.EnergyVelocity

/-!
# The work identity for the forced velocity

In the spectral power identity the dual functional acts on the velocity
itself. The transport form vanishes on the diagonal. Adding back the
viscous dissipation leaves the work of the prescribed force.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

set_option maxHeartbeats 1000000 in
theorem EnergyVelocity.work (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ)
    (hf : MemLp F 2 τ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖a.U t‖^2 + 2 * ν * (∫ r in (0:ℝ)..t, ‖curl Ω (a.w r)‖^2) =
      ‖x‖^2 + 2 * (∫ r in (0:ℝ)..t, ⟪a.U r,F r⟫_ℝ) := by
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  let D := velocityRHS l ν F a.w
  have hx : x ∈ Solenoidal Ω := a.initial ▸ a.tangent 0 ⟨le_rfl,ht.1.trans ht.2⟩
  have hm (r : ℝ) (hr : r ∈ Icc 0 T) (i : m.ι) :
      ⟪(m.velocity i).val,a.U r⟫_ℝ = h.coeff m x D i r := by
    simpa only [Domain.coeff,D,h.modeJet_val] using a.equation l r hr (h.modeJet m i)
  have hp := h.trajectory_power m x hx a.w D (a.dual l hf) a.energy a.U
    a.tangent a.agrees hm t ht
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hd : IntervalIntegrable (fun r => D r (a.w r)) volume 0 t := by
    have hi : IntegrableOn (fun r => D r (a.w r)) (Icc 0 T) :=
      power_integrable (a.dual l hf) a.energy
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set hs)
  have hc : IntervalIntegrable (fun r => ‖curl Ω (a.w r)‖^2) volume 0 t := by
    have hi : IntegrableOn (fun r => ‖curl Ω (a.w r)‖^2) (Icc 0 T) :=
      (a.energy.continuousLinearMap_comp (curl Ω)).integrable_norm_pow (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set hs)
  have he : (∫ r in (0:ℝ)..t, ⟪a.U r,F r⟫_ℝ) =
      ∫ r in (0:ℝ)..t, D r (a.w r) + ν * ‖curl Ω (a.w r)‖^2 := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hs)
      a.agrees] with r hr
    rw [hr,show D = velocityRHS l ν F a.w from rfl,velocityRHS_apply,
      l.convection_diagonal h,real_inner_self_eq_norm_sq,sub_zero,sub_add_cancel]
  rw [he,intervalIntegral.integral_add hd (hc.const_mul ν),intervalIntegral.integral_const_mul,hp]
  ring

end LocalizedBoundary
