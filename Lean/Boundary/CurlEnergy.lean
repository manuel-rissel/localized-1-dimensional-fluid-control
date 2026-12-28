module

public import Boundary.ScalarCancellation
public import Boundary.CurlFlux
public import Boundary.Balance

/-!
# Dissipation of enstrophy under fixed body forcing

The transport of vorticity cancels when paired against its own gradient.
Young's inequality absorbs half of the dissipation. The remaining work
is bounded by the squared L² norm of the prescribed body force.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

private theorem enstrophy_of_power (hν : 0 < ν)
    {F G A : ℝ → H Ω} {z : ℝ → Scalar Ω}
    (hf : MemLp F 2 τ) (hG : MemLp G 2 τ) (ha : MemLp A 2 τ)
    (hp : ∀ᵐ r ∂τ, 2 * ⟪G r,A r⟫_ℝ + ν * ‖G r‖^2 ≤ ν⁻¹ * ‖F r‖^2)
    (t : ℝ) (ht : t ∈ Icc 0 T)
    (he : ‖z t‖^2 - ‖z 0‖^2 = 2 * (∫ r in (0:ℝ)..t, ⟪G r,A r⟫_ℝ)) :
    ‖z t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖G r‖^2) ≤ ‖z 0‖^2 + ν⁻¹ * (∫ r in Icc 0 T, ‖F r‖^2) := by
  have hs : Ioc 0 t ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hi : IntegrableOn (fun r => ⟪G r,A r⟫_ℝ) (Icc 0 T) := by
    refine (hG.norm.integrable_mul ha.norm).mono'
      (hG.aestronglyMeasurable.inner ha.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun r => norm_inner_le_norm _ _
  have hj : IntegrableOn (fun r => ‖G r‖^2) (Icc 0 T) :=
    hG.integrable_norm_pow (by norm_num)
  have hk : IntegrableOn (fun r => ‖F r‖^2) (Icc 0 T) :=
    hf.integrable_norm_pow (by norm_num)
  have hb := integral_mono_ae (((hi.mono_set hs).const_mul 2).add ((hj.mono_set hs).const_mul ν))
    ((hk.mono_set hs).const_mul ν⁻¹) (ae_restrict_of_ae_restrict_of_subset hs hp)
  simp only [Pi.add_apply] at hb
  rw [integral_add ((hi.mono_set hs).const_mul 2) ((hj.mono_set hs).const_mul ν),
    integral_const_mul,integral_const_mul,integral_const_mul] at hb
  have hf' : (∫ r in Ioc 0 t, ‖F r‖^2) ≤ ∫ r in Icc 0 T, ‖F r‖^2 :=
    integral_mono_measure (Measure.restrict_mono_set _ hs)
      (Eventually.of_forall fun _ => sq_nonneg _) hk
  rw [intervalIntegral.integral_of_le ht.1] at he ⊢
  linarith only [he,hb,mul_le_mul_of_nonneg_left hf' (inv_nonneg.mpr hν.le)]

theorem Domain.enstrophy_estimate (h : Domain Ω Γ) (hν : 0 < ν)
    {F : ℝ → H Ω} {u : ℝ → X Ω} {G : ℝ → H Ω} {z : ℝ → Scalar Ω}
    (hf : MemLp F 2 τ) (hG : MemLp G 2 τ)
    (ha : MemLp (fun r => curlFlux ν (u r) (G r) (F r)) 2 τ)
    (hg : ∀ᵐ r ∂τ, DirichletGraph (curl Ω (u r)) (G r))
    (t : ℝ) (ht : t ∈ Icc 0 T)
    (he : ‖z t‖^2 - ‖z 0‖^2 =
      2 * (∫ r in (0:ℝ)..t, ⟪G r,curlFlux ν (u r) (G r) (F r)⟫_ℝ)) :
    ‖z t‖^2 + ν * (∫ r in (0:ℝ)..t, ‖G r‖^2) ≤ ‖z 0‖^2 + ν⁻¹ * (∫ r in Icc 0 T, ‖F r‖^2) := by
  refine enstrophy_of_power hν hf hG ha ?_ t ht he
  filter_upwards [hg] with r hr
  rw [curlFlux,inner_add_right,inner_sub_right,h.advect_cancel (u r) hr,real_inner_smul_right,
    real_inner_self_eq_norm_sq,pairing_turnField]
  linarith only [force_pair_bound hν (F r) (G r)]

end LocalizedBoundary
