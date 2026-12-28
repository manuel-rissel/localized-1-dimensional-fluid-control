module
public import SingleControl.ResetTime
public import Boundary.StrongEvolution
public import Boundary.CausalEnergy
public import Boundary.VelocityLady
public import Boundary.GalerkinTime
public import Boundary.EnergyFlow

/-!
# Deviation from a constant during a free Navier–Stokes interval

The weak vorticity equation bounds time increments by the integral
of the curl flux. A uniform enstrophy bound and the planar interpolation
estimates control that flux by the dissipated energy and the given force.
-/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 900000
variable {Ω Γ : Set Plane} {ν T M t : ℝ} {z : ℝ → Scalar Ω} {F A : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem flux_increment (hw : WeakFlux T z A) (ha : MemLp A 2 τ)
    (ht : t ∈ Icc 0 T) {ψ : Scalar Ω} {V : H Ω}
    (hp : WeakPoisson (z t - z 0) ψ V) :
    ‖V‖ ^ 2 ≤ t * (∫ r, ‖A r‖ ^ 2 ∂τ) := by
  have he := hp.graph.energy_test hp
  rw [real_inner_self_eq_norm_sq,hw.graph hp.graph ht] at he
  have hv : ‖V‖ ≤ ‖∫ r in (0:ℝ)..t, A r‖ := by
    by_cases h : V = 0
    · simp [h]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
    rw [← sq,he]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have heq : (∫ r in (0:ℝ)..t, A r) = ∫ r in (0:ℝ)..t, ha.toLp A r := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) ha.coeFn_toLp.symm)
  rw [heq] at hv
  have hi := GalerkinTime.norm_intervalIntegral_coeFn_L2_restrict_Icc_le
    (ha.toLp A) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  refine (pow_le_pow_left₀ (norm_nonneg _) (hv.trans hi) 2).trans_eq ?_
  rw [mul_pow,sub_zero,abs_of_nonneg ht.1,Real.sq_sqrt ht.1,Lp.norm_sq_eq_integral_norm_sq]
  exact congrArg (t * ·) (integral_congr_ae (ha.coeFn_toLp.mono (fun _ h => by simp only [h])))

theorem advect_estimate (dom : Domain Ω Γ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X Ω, ∀ G : H Ω,
      DirichletGraph (curl Ω u) G → ‖curl Ω u‖ ^ 2 ≤ M →
        ‖advect u (curl Ω u)‖^2 ≤ C * (1 + ‖G‖^2) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  let R := (reconstruction dom.curl_bijective).toContinuousLinearMap
  let B := K * ‖curl Ω‖ * ‖val Ω‖ * ‖R‖^2 * M
  have hK := l.nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B * (1 + ladyConstant^2 * M),by positivity,?_⟩
  intro u G hg hu
  have hr : ‖u‖ ≤ ‖R‖ * ‖curl Ω u‖ := by
    have h := R.le_opNorm (curl Ω u)
    rwa [show R (curl Ω u) = u from reconstruction_curl dom.curl_bijective u] at h
  have hv := (val Ω).le_opNorm u
  have hb : K * ‖curl Ω‖ * ‖val Ω u‖ * ‖u‖ ≤ B := by
    calc
      _ ≤ K * ‖curl Ω‖ * (‖val Ω‖ * ‖u‖) * ‖u‖ := by gcongr
      _ = K * ‖curl Ω‖ * ‖val Ω‖ * ‖u‖^2 := by ring
      _ ≤ K * ‖curl Ω‖ * ‖val Ω‖ * (‖R‖ * ‖curl Ω u‖)^2 := by gcongr
      _ = K * ‖curl Ω‖ * ‖val Ω‖ * ‖R‖^2 * ‖curl Ω u‖^2 := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hu (by positivity)
  have hs : (scalarFour (curl Ω u))^2 ≤ (1 + ladyConstant^2 * M) * (1 + ‖G‖^2) := by
    let a := scalarFour (curl Ω u)
    have h₁ : a^4 ≤ ladyConstant^2 * M * ‖G‖^2 :=
      hg.lady.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (sq_nonneg _))
    change a^2 ≤ _
    nlinarith only [h₁,sq_nonneg (a^2-1),sq_nonneg (‖G‖),mul_nonneg (sq_nonneg ladyConstant) hM]
  rw [mul_assoc B]
  exact (advect_sq l u hg).trans (mul_le_mul hb hs (sq_nonneg _) hB)

theorem flux_estimate (dom : Domain Ω Γ) (ν : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X Ω, ∀ G F : H Ω,
      DirichletGraph (curl Ω u) G → ‖curl Ω u‖ ^ 2 ≤ M →
      ‖curlFlux ν u G F‖^2 ≤ C * (1 + ‖G‖^2 + ‖F‖^2) := by
  obtain ⟨B,hB,h⟩ := advect_estimate dom hM
  refine ⟨3*(B+ν^2+1),by positivity,?_⟩
  intro u G F hg hu
  let b := ‖advect u (curl Ω u)‖
  have he : ‖curlFlux ν u G F‖ ≤ b + ‖ν‖*‖G‖ + ‖F‖ := by
    rw [curlFlux]
    refine (norm_add_le _ _).trans (add_le_add ?_ (turnField_norm _).le)
    rw [← norm_smul]
    exact norm_sub_le _ _
  have hb : b^2 ≤ B * (1 + ‖G‖^2) := h u G hg hu
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  have hr : ‖ν‖ ^ 2 = ν^2 := by rw [Real.norm_eq_abs,sq_abs]
  have hp : (‖ν‖*‖G‖)^2 = ν^2 * ‖G‖^2 := by rw [mul_pow,hr]
  nlinarith only [hb,hp,sq_nonneg (b-‖ν‖*‖G‖),sq_nonneg (b-‖F‖),sq_nonneg (‖ν‖*‖G‖-‖F‖),
    mul_nonneg hB (sq_nonneg ‖F‖),sq_nonneg ν,mul_nonneg (sq_nonneg ν) (sq_nonneg ‖F‖),
    sq_nonneg ‖G‖]

variable {x : H Ω} {a : EnergyVelocity Ω ν T x F}

theorem derivative_estimate (dom : Domain Ω Γ) (ν : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {x : X Ω} {F : ℝ → H Ω} {a : EnergyVelocity Ω ν T (val Ω x) F},
      ∀ p : CurlPath a, MemLp F 2 (volume.restrict (Icc 0 T)) → 0 ≤ T →
      (∀ t ∈ Icc 0 T, ‖p.z t‖^2 ≤ M) →
      (∫ r in Icc (0:ℝ) T, ‖curlFlux ν (a.w r) (p.G r) (F r)‖^2) ≤
        C * (T + (∫ r in Icc (0:ℝ) T, ‖p.G r‖^2) + ∫ r in Icc (0:ℝ) T, ‖F r‖^2) := by
  obtain ⟨C,hC,h⟩ := flux_estimate dom ν hM
  refine ⟨C,hC,?_⟩
  intro T x F a p hf hT hb
  have hi := p.flux.integrable_norm_pow (p := 2) (by norm_num)
  have hg := p.dissipation.integrable_norm_pow (p := 2) (by norm_num)
  have hj := hf.integrable_norm_pow (p := 2) (by norm_num)
  have h₁ : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc (0:ℝ) T)) :=
    integrable_const _
  have he := integral_mono_ae hi (((h₁.add hg).add hj).const_mul C) (by
    filter_upwards [p.gradient,p.agrees,ae_restrict_mem measurableSet_Icc] with t ht he ht'
    rw [he] at ht
    exact h _ _ _ ht (he ▸ hb t ht'))
  rw [integral_const_mul,integral_add' (h₁.add hg) hj,integral_add' h₁ hg,
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hT,smul_eq_mul,mul_one] at he
  exact he

/-- The estimate may start at any point of a mesh interval, including
its left endpoint, with only the cost of the force on the remaining part. -/
theorem terminal_energy (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 τ)
    (p : CurlPath a) (ht : t ∈ Icc 0 T) :
    ‖p.z T‖^2 ≤ ‖p.z t‖^2 + ν⁻¹ * (∫ r in Ioc t T, ‖F r‖^2) := by
  let A (r : ℝ) := curlFlux ν (a.w r) (p.G r) (F r)
  let g (r : ℝ) := ⟪p.G r,A r⟫_ℝ
  have hi : IntegrableOn g (Icc 0 T) := by
    refine (p.dissipation.norm.integrable_mul p.flux.norm).mono'
      (p.dissipation.aestronglyMeasurable.inner p.flux.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun r => norm_inner_le_norm _ _
  have hh {u : ℝ} (hu : u ∈ Icc 0 T) := p.equation.chain p.continuous p.flux p.dissipation p.gradient hu
  have hT := ht.1.trans ht.2
  have he : ‖p.z T‖^2 - ‖p.z t‖^2 = 2 * (∫ r in Ioc t T, g r) := by
    have h₁ := hh (right_mem_Icc.mpr hT)
    have h₂ := hh ht
    rw [← intervalIntegral.integral_of_le ht.2]
    have h₃ : IntervalIntegrable g volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
    have h₄ : IntervalIntegrable g volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set (Icc_subset_Icc_right ht.2))
    rw [← intervalIntegral.integral_interval_sub_left h₃ h₄]
    unfold g A
    linarith only [h₁,h₂]
  have hs : Ioc t T ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
  have hj : IntegrableOn (fun r => ‖F r‖^2) (Icc 0 T) := hf.integrable_norm_pow (by norm_num)
  have h : ∀ᵐ r ∂τ, 2 * g r ≤ ν⁻¹ * ‖F r‖^2 := by
    filter_upwards [p.gradient,p.agrees] with r hg hz
    rw [hz] at hg
    unfold g A
    rw [curlFlux,inner_add_right,inner_sub_right,dom.advect_cancel (a.w r) hg,
      real_inner_smul_right,real_inner_self_eq_norm_sq,pairing_turnField]
    linarith only [force_pair_bound hν (F r) (p.G r),mul_nonneg hν.le (sq_nonneg ‖p.G r‖)]
  have hbound := integral_mono_ae ((hi.mono_set hs).const_mul 2)
    ((hj.mono_set hs).const_mul ν⁻¹) (ae_restrict_of_ae_restrict_of_subset hs h)
  rw [integral_const_mul,integral_const_mul] at hbound
  linarith only [he,hbound]

end SingleControl.Reset
