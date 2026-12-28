module

public import Boundary.CurlPath
public import Boundary.FinalInterval

/-!
# Curl comparison on a terminal subinterval

In the difference equation the first velocity transports the vorticity
difference. This term cancels. The remaining product involves only the
reference vorticity and the velocity difference. The two terms paired
with the gradient are absorbed separately by the dissipation.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {ν T K : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

def curlConstant (Ω : Set Plane) (K ν : ℝ) : ℝ :=
  |ν⁻¹| * max 1 (K * ‖curl Ω‖)

theorem curlConstant_nonneg (Ω : Set Plane) (K ν : ℝ) : 0 ≤ curlConstant Ω K ν :=
  mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))

private theorem inner_young (hν : 0 < ν) (G A : H Ω) :
    2 * ⟪G,A⟫_ℝ ≤ ν * ‖G‖^2 + ν⁻¹ * ‖A‖^2 := by
  have he := (le_abs_self _).trans (abs_real_inner_le_norm G A)
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_of_mul_le_mul_left _ hν
  rw [mul_add,← mul_assoc ν ν⁻¹,mul_inv_cancel₀ hν.ne']
  nlinarith only [sq_nonneg (ν * ‖G‖ - ‖A‖)]

private theorem flux_difference (h : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (hν : 0 < ν) (u v : X Ω) (G D F Hf : H Ω)
    (hu : DirichletGraph (curl Ω u) G) (hv : DirichletGraph (curl Ω v) D) :
    2 * ⟪G-D,curlFlux ν u G F - curlFlux ν v D Hf⟫_ℝ ≤ curlConstant Ω K ν *
      (‖F-Hf‖^2 + ‖val Ω (u-v)‖ * ‖u-v‖ * (scalarFour (curl Ω v))^2) := by
  have he : curlFlux ν u G F - curlFlux ν v D Hf =
      advect u (curl Ω u - curl Ω v) + advect (u-v) (curl Ω v) -
        ν • (G-D) + turnField Ω (F-Hf) := by
    rw [← advect_sub l u v hu hv,smul_sub,map_sub,curlFlux,curlFlux]
    abel
  rw [he,inner_add_right,inner_sub_right,inner_add_right,h.advect_cancel u (hu.sub hv),
    real_inner_smul_right,real_inner_self_eq_norm_sq,pairing_turnField]
  refine le_trans (b := ν⁻¹ * (‖F-Hf‖^2 + ‖advect (u-v) (curl Ω v)‖^2)) ?_ ?_
  · linarith only [inner_young hν (G-D) (advect (u-v) (curl Ω v)),
      force_pair_bound hν (F-Hf) (G-D)]
  rw [curlConstant,abs_of_pos (inv_pos.mpr hν),mul_assoc ν⁻¹,mul_add (max _ _)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hν.le)
  apply add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  refine (advect_sq l (u-v) hv).trans ?_
  rw [mul_assoc (K * ‖curl Ω‖),mul_assoc (K * ‖curl Ω‖)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem WeakFlux.sub {z w : ℝ → Scalar Ω} {A B : ℝ → H Ω}
    (hz : WeakFlux T z A) (hw : WeakFlux T w B)
    (ha : MemLp A 2 τ) (hb : MemLp B 2 τ) : WeakFlux T (z-w) (A-B) := by
  intro v t ht
  have hi {C : ℝ → H Ω} (hc : MemLp C 2 τ) : IntervalIntegrable C volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    exact IntegrableOn.mono_set (t := Icc 0 T) (hc.integrable (by norm_num))
      (Icc_subset_Icc_right ht.2)
  have he : (z-w) t - (z-w) 0 = (z t - z 0) - (w t - w 0) := by
    simp only [Pi.sub_apply]
    abel
  rw [he,inner_sub_right,hz v t ht,hw v t ht]
  simp only [Pi.sub_apply,intervalIntegral.integral_sub (hi ha) (hi hb),inner_sub_right]

namespace CurlPath
variable {x y : H Ω} {F Hf : ℝ → H Ω}
  {a : EnergyVelocity Ω ν T x F} {b : EnergyVelocity Ω ν T y Hf}

theorem four_memLp (q : CurlPath b) :
    MemLp (fun t => (scalarFour (q.z t))^2) 2 τ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous
  have hm := scalarFour_aestronglyMeasurable (μ := τ) (q.continuous.aestronglyMeasurable measurableSet_Icc)
  apply (memLp_two_iff_integrable_sq (hm.pow 2)).mpr
  have hi : Integrable (fun r => ‖q.G r‖^2) τ :=
    q.dissipation.integrable_norm_pow (by norm_num)
  refine (hi.const_mul (ladyConstant^2 * M^2)).mono' ((hm.pow 2).pow 2) ?_
  filter_upwards [q.gradient,ae_restrict_mem measurableSet_Icc] with t ht ht'
  change ‖((scalarFour (q.z t))^2)^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _),← pow_mul]
  exact ht.lady.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hM t ht') 2) (sq_nonneg _)) (sq_nonneg _))

theorem mixed_integrable (q : CurlPath b) (a : EnergyVelocity Ω ν T x F) :
    IntegrableOn (Free.mixed (a.w-b.w) (fun r => (scalarFour (q.z r))^2)) (Icc 0 T) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (a.continuous.sub b.continuous)
  refine Free.mixed_integrable (C := M) (e := M) ?_ (a.energy.sub b.energy) q.four_memLp
  filter_upwards [a.difference_agrees b,ae_restrict_mem measurableSet_Icc] with t ht ht'
  rw [← ht,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM _ ht') 2

private theorem difference_of_power {z : ℝ → Scalar Ω} {D A : ℝ → H Ω} {X₀ Y : ℝ → ℝ}
    {C : ℝ} (hw : WeakFlux T z A) (hz : ContinuousOn z (Icc 0 T))
    (ha : MemLp A 2 τ) (hd : MemLp D 2 τ)
    (hg : ∀ᵐ t ∂τ, DirichletGraph (z t) (D t))
    (hx : IntegrableOn X₀ (Icc 0 T)) (hy : IntegrableOn Y (Icc 0 T))
    (hp : ∀ᵐ t ∂τ, 2 * ⟪D t,A t⟫_ℝ ≤ C * (X₀ t + Y t)) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖z T‖^2 ≤ ‖z s‖^2 + C * ((∫ t in Ioo s T, X₀ t) + ∫ t in Ioo s T, Y t) := by
  have ht : T ∈ Icc (0:ℝ) T := ⟨hs.1.trans hs.2,le_rfl⟩
  have hi : IntegrableOn (fun t => ⟪D t,A t⟫_ℝ) (Icc 0 T) := by
    refine (hd.norm.integrable_mul ha.norm).mono'
      (hd.aestronglyMeasurable.inner ha.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t => norm_inner_le_norm _ _
  have hiT := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hi
  have his := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (hi.mono_set (Icc_subset_Icc_right hs.2))
  have he : ‖z T‖^2 - ‖z s‖^2 = 2 * (∫ t in Ioo s T, ⟪D t,A t⟫_ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs.2,
      ← intervalIntegral.integral_interval_sub_left hiT his,mul_sub,
      ← hw.chain hz ha hd hg ht,← hw.chain hz ha hd hg hs]
    ring
  have hsub : Ioo s T ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)
  have hb := integral_mono_ae ((hi.mono_set hsub).const_mul 2)
    (((hx.mono_set hsub).add (hy.mono_set hsub)).const_mul C)
    (ae_restrict_of_ae_restrict_of_subset hsub hp)
  simp only [Pi.add_apply,integral_const_mul,integral_add (hx.mono_set hsub) (hy.mono_set hsub)] at hb
  exact sub_le_iff_le_add'.mp (he.le.trans hb)

theorem difference (p : CurlPath a) (q : CurlPath b) (h : Domain Ω Γ)
    (l : VelocityInterpolation Ω K) (hν : 0 < ν) (hf : MemLp F 2 τ) (hg : MemLp Hf 2 τ)
    (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖p.z T - q.z T‖^2 ≤ ‖p.z s - q.z s‖^2 + curlConstant Ω K ν *
      ((∫ t in Ioo s T, ‖F t - Hf t‖^2) +
        ∫ t in Ioo s T, Free.mixed (a.w-b.w) (fun r => (scalarFour (q.z r))^2) t) := by
  have he := p.equation.sub q.equation p.flux q.flux
  have hd : ∀ᵐ t ∂τ, DirichletGraph ((p.z-q.z) t) ((p.G-q.G) t) := by
    filter_upwards [p.gradient,q.gradient] with t hp hq using hp.sub hq
  have hi : IntegrableOn (fun t => ‖F t - Hf t‖^2) (Icc 0 T) :=
    (hf.sub hg).integrable_norm_pow (by norm_num)
  refine difference_of_power (C := curlConstant Ω K ν) he (p.continuous.sub q.continuous)
    (p.flux.sub q.flux) (p.dissipation.sub q.dissipation) hd hi (q.mixed_integrable a) ?_ s hs
  filter_upwards [p.gradient,q.gradient,p.agrees,q.agrees] with t hp hq h₁ h₂
  rw [h₁] at hp
  rw [h₂] at hq
  simp only [Free.mixed,Pi.sub_apply,h₂]
  exact flux_difference h l hν (a.w t) (b.w t) (p.G t) (q.G t) (F t) (Hf t) hp hq

end CurlPath
end LocalizedBoundary
