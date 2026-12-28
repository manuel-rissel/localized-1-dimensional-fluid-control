module

public import SingleControl.EnergyTorusPerturbation

/-! # Uniform bounds and affine approximation for smooth forced passages

The argument adapts Planar.TorusCriterion.Estimate (Apache-2.0) to the accelerated force trajectory. -/

@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open PhysicalQuadratic CoreTransportSobolev ViscousProfiles PhysicalScaling
open PhysicalHydrodynamicRemainder PhysicalForcedReference
open PhysicalControlReachability (rhs)
open CanonicalLinearizedProjection (Family)
open ScalarForcing.Coast

variable {F : Family} {u : SmoothField} {ν h δ : ℝ} {Y : ℝ → SmoothField}
open HigherEnergyEvolution HigherEnergyForcing PhysicalPulseBounds
private theorem scaled_time (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    h*t ∈ Icc (0:ℝ) h :=
  ⟨mul_nonneg hh.le ht.1,mul_le_of_le_one_right hh.le ht.2⟩

/-- Bounds on all sufficiently short physical intervals, uniformly in
the compression factor. -/
theorem bounded (D : SmoothForcedEvolution.Data ν) (hν : 0 ≤ ν) (hh : 0 < h)
    (hY : Driven F h Y) (hu : u ∈ solenoidalFields) (n : ℕ) (hn : 4 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) h,
      ‖realize n (perturbation D F Y u δ t)‖ ≤ M := by
  have hy : ContinuousOn (fun t => realize (n+3) (Y t)) (Icc (0:ℝ) h) :=
    hY.background.cont _
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0 (left_mem_Icc.mpr hh.le))
  let B := h*A
  let F := ν * (viscousConstant * B)
  let M := ‖realize n u‖
  have hB : 0 ≤ B := mul_nonneg hh.le hA
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖realize (n+3) (h • Y (h*s))‖ ≤ B := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (ha _ (scaled_time hh hs)) hh.le
  have ht : Tendsto (fun δ : ℝ => h*δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((show Continuous (fun δ : ℝ => h*δ) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ⟨_,uniformHighBound_nonneg n B F M,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually (Iio_mem_nhds (smallParameterThreshold_pos n B F M))]
    with k hk₀ hk
  change 0 < k at hk₀
  intro t ht'
  have hunit : t/h ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht'.1 hh.le,(div_le_one hh).mpr ht'.2⟩
  have H := ((viscous D hY hh hu hk₀).stretch hh).unit_bound
    (fun s hs => solenoidalFields.smul_mem _ (hY.sol _ (scaled_time hh hs))) n hn
    hν (by positivity) hB (norm_nonneg (realize n u)) (by rw [mul_zero,initial])
    hb (le_of_lt hk) _ hunit
  rwa [mul_div_cancel₀ _ hh.ne'] at H

theorem high (D : SmoothForcedEvolution.Data ν) (hν : 0 ≤ ν) (hh : 0 < h)
    (hY : Driven F h Y) (m : ℕ) (hm : 1 ≤ m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : SmoothField, u ∈ solenoidalFields →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 (δ*h),
        δ * ‖realize (m+3) (accelerated D F Y u δ t)‖ ≤ L := by
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hY.background.cont (m+3))
  have hB := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr hh.le))
  refine ⟨B+1,by positivity,?_⟩
  intro v hv
  obtain ⟨C,_,hc⟩ := bounded D hν hh hY hv (m+3) (by omega)
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * C < 1 :=
    nhdsWithin_le_nhds ((show Continuous (fun t : ℝ => t*C) by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by simp : (0:ℝ)*C < 1)))
  filter_upwards [hc,hs,eventually_mem_nhdsWithin] with δ hd hsmall hδ
  change 0 < δ at hδ
  intro t ht
  have he : ansatz Y (perturbation D F Y v δ) δ t = accelerated D F Y v δ t := by
    rw [ansatz,perturbation,remainder,mul_div_cancel₀ _ hδ.ne',add_sub_cancel]
  rw [← he]
  exact (ansatz_bound _ hδ hb hd ht).trans (add_le_add le_rfl hsmall.le)

theorem endpoint (D : SmoothForcedEvolution.Data ν) (hν : 0 ≤ ν) (hh : 0 < h)
    (hY : Driven F h Y) {V : ℝ → SmoothField} (hV : Affine ν h Y V)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      dist (realize m (accelerated D F Y (V 0) δ (δ*h)))
        (δ⁻¹ • realize m (Y h) + realize m (V h)) < ε := by
  let n := m+4
  have hn : 4 ≤ n := by omega
  have hu := hV.sol 0 (left_mem_Icc.mpr hh.le)
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hY.background.cont (n+3))
  have hB := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr hh.le))
  have hv : ContinuousOn (fun t => realize (n+2) (V t)) (Icc (0:ℝ) h) :=
    fun _ ht => (hV.deriv _ _ ht).continuousAt.continuousWithinAt
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨L,hL,hl⟩ := bounded D hν hh hY hu (n+2) (by omega)
  let C := max L A
  have hC : 0 ≤ C := hL.trans (le_max_left _ _)
  let E := fun δ : ℝ => Real.exp (linearCoefficient n B * h) *
    ((forcingCoefficient n ((δ+0)*residualConstant n ν C))^2 * h)
  have he : Continuous E := by unfold E forcingCoefficient; fun_prop
  have he₀ : E 0 = 0 := by simp [E,forcingCoefficient]
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, E δ < ε^2 :=
    nhdsWithin_le_nhds ((he.tendsto 0).eventually (gt_mem_nhds (he₀.trans_lt (sq_pos_of_pos hε))))
  have h0 : Viscous ν h 0 Y V :=
    ⟨hV.sol,fun j t ht => by rw [zero_smul,add_zero]; exact hV.deriv j t ht⟩
  filter_upwards [hl,hs,eventually_mem_nhdsWithin] with δ hbound hsmall hδ
  change 0 < δ at hδ
  have herr := linear_error hν hh hY.background n hn hB hC hδ.le le_rfl hb
    (fun t ht => (hbound t ht).trans (le_max_left _ _))
    (fun t ht => (ha t ht).trans (le_max_right _ _)) (viscous D hY hh hu hδ) h0
    (initial _ _ _ _ _) h (right_mem_Icc.mpr hh.le)
  have hx := (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (herr.trans_lt hsmall)
  have hh' := (PhysicalFreeBounds.realize_norm_mono (show m ≤ n by omega) _).trans_lt hx
  rw [map_sub,perturbation,remainder,map_sub,map_smul,sub_sub] at hh'
  rwa [dist_eq_norm]

end SingleControl.Energy.Torus
