module
public import Boundary.ForcedEvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# From mode equations to the weak equation

The residual at each fixed time is a continuous linear functional of the
spatial test. Its values on the modes determine it by convergence of the
strong projections. The resulting scalar primitives are absolutely continuous,
so integration by parts gives the equation against smooth time tests.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial
open scoped InnerProductSpace Topology

variable {Ω Γ : Set Plane} {T t : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- A continuous linear functional on the velocity space is determined by
its values on the Dirichlet modes. -/
theorem Domain.vanish_of_modes (h : Domain Ω Γ) (m : DirichletModes Ω)
    (L : X Ω →L[ℝ] ℝ) (hL : ∀ i, L (h.modeJet m i) = 0) (v : X Ω) : L v = 0 := by
  have hp (s : Finset m.ι) : m.strongProjection h.curl_bijective s v =
      ∑ i ∈ s, ⟪(m.velocity i).val, val Ω v⟫_ℝ • h.modeJet m i := by
    apply val_injective h.isOpen
    rw [m.projection_velocity h.isOpen (h2_of_smooth h.isOpen h.bounded h.smooth),
      m.velocityProjection_apply, map_sum]
    simp only [map_smul, h.modeJet_val]
  have ht := (L.continuous.tendsto v).comp (m.projection_converges h.curl_bijective v)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun s ↦ by
    simp only [Function.comp_apply, hp, map_sum, map_smul, hL, smul_zero, Finset.sum_const_zero])

private theorem integral_dual_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 τ) (ht : t ∈ Icc 0 T) (v : E) :
    (∫ r in (0:ℝ)..t, D r) v = ∫ r in (0:ℝ)..t, D r v := by
  have hi : IntegrableOn D (Icc 0 T) := hd.integrable (by norm_num)
  apply ContinuousLinearMap.intervalIntegral_apply
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hi.mono_set (Icc_subset_Icc_right ht.2))

private theorem integrable_dual_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 τ) (v : E) :
    IntegrableOn (fun t ↦ D t v) (Icc 0 T) :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hd.integrable (by norm_num))

/-- The integrated identity holds at the same time for every spatial test. -/
theorem Domain.integrated_all_tests (h : Domain Ω Γ) (m : DirichletModes Ω)
    (x : H Ω) (z : ℝ → H Ω) (D : ℝ → X Ω →L[ℝ] ℝ) (ht : t ∈ Icc 0 T)
    (hd : MemLp D 2 τ)
    (hm : ∀ i, ⟪(m.velocity i).val,z t⟫_ℝ = ⟪(m.velocity i).val,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, D r (h.modeJet m i)) (v : X Ω) :
    ⟪val Ω v,z t⟫_ℝ = ⟪val Ω v,x⟫_ℝ + ∫ r in (0:ℝ)..t, D r v := by
  let L : X Ω →L[ℝ] ℝ := (innerSL ℝ (z t)).comp (val Ω) -
    ((innerSL ℝ x).comp (val Ω) + ∫ r in (0:ℝ)..t, D r)
  have hz (u : X Ω) : L u = 0 ↔
      ⟪val Ω u,z t⟫_ℝ = ⟪val Ω u,x⟫_ℝ + ∫ r in (0:ℝ)..t, D r u := by
    rw [real_inner_comm (z t), real_inner_comm x]
    simp only [L, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sub_eq_zero]
    rw [integral_dual_apply (E := X Ω) hd ht]
  exact (hz v).mp (h.vanish_of_modes m L (fun i ↦ (hz _).mpr (by
    rw [h.modeJet_val]
    exact hm i)) v)

/-- Integration by parts for a scalar primitive given on the time interval. -/
theorem primitive_time_test {a : ℝ} {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, f t = a + ∫ r in (0:ℝ)..t, g r)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : tsupport χ ⊆ Ioo 0 T) :
    (∫ t in Ioo 0 T, deriv χ t * f t + χ t * g t) = 0 := by
  by_cases hT : 0 < T
  · have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hg
    let F := fun t ↦ a + ∫ r in (0:ℝ)..t, g r
    have hF : AbsolutelyContinuousOnInterval F 0 T :=
      (ContDiffOn.absolutelyContinuousOnInterval (f := fun _ ↦ a) contDiffOn_const).add
        (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
    have hc : AbsolutelyContinuousOnInterval χ 0 T :=
      (hχ.of_le (by simp) |>.contDiffOn).absolutelyContinuousOnInterval
    have h₀ : χ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl _) (hs h).1
    have h₁ : χ T = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl _) (hs h).2
    have he := hc.integral_deriv_mul_eq_sub hF
    rw [h₀, h₁, zero_mul, zero_mul, sub_zero] at he
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    refine (intervalIntegral.integral_congr_ae ?_).trans he
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
    have hct := uIoc_subset_uIcc hmem
    have hd : deriv F t = g t := ((ht hct 0 (by simp)).const_add a).deriv
    rw [hd, hp t (by rwa [uIcc_of_le hT.le] at hct)]
  · simp [Ioo_eq_empty hT]

/-- The space-time weak equation for a fixed spatial test and a smooth
scalar time test supported in the open time interval. -/
theorem Domain.weak_all_tests (h : Domain Ω Γ) (m : DirichletModes Ω)
    (x : H Ω) (z : ℝ → H Ω) (D : ℝ → X Ω →L[ℝ] ℝ) (hd : MemLp D 2 τ)
    (hm : ∀ t ∈ Icc 0 T, ∀ i, ⟪(m.velocity i).val,z t⟫_ℝ = ⟪(m.velocity i).val,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, D r (h.modeJet m i))
    (v : X Ω) (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : tsupport χ ⊆ Ioo 0 T) :
    (∫ t in Ioo 0 T, deriv χ t * ⟪val Ω v,z t⟫_ℝ + χ t * D t v) = 0 := by
  have hg : IntegrableOn (fun t ↦ D t v) (Icc 0 T) :=
    integrable_dual_apply (E := X Ω) hd v
  exact primitive_time_test hg (fun t ht ↦ h.integrated_all_tests m x z D ht hd (hm t ht) v) χ hχ hs

end LocalizedBoundary
