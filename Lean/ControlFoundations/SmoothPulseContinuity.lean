module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothPulseEstimate
public import ControlFoundations.ScaleContinuity

/-!
# Continuous dependence for the smooth direct pulse

For a fixed positive duration the smooth pulse endpoint depends
continuously on both the incoming velocity and the two amplitudes.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothPulseContinuity

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalActuatorCoefficients PhysicalControlWords SmoothPulseEstimate

theorem continuous_endpoint {K : Type*} [TopologicalSpace K]
    (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (v : K → SmoothField) (hv : ∀ p, v p ∈ solenoidalFields)
    (hc : Continuous (fun p => realize m (v p))) (b : K → Fin 2 → ℝ)
    (hb : Continuous b) :
    Continuous (fun p => realize m ((ConstructedSmoothEvolution.smoothForce ν hν).curve
      (v p) (family (∑ i, b p i • g i) δ) δ)) := by
  choose u hu using fun p => exists_trajectory m g hν hδ (v p) (hv p) (b p)
  refine ScaleContinuity.continuous_terminal_of_joint m hm g hν hδ _ _ hc u
    (fun p => coeff δ (b p)) (fun p => coeff_contDiff _ _)
    (fun p => coeff_tsupport hδ _) hu ?_
  exact ((scalar_contDiff δ).continuous.comp continuous_snd).smul (hb.comp continuous_fst)

open HigherEnergyEvolution ReturnClock PhysicalSobolevLowering MeasureTheory

private theorem realization_sum (m : ℕ) (g : Fin 2 → SmoothField) (b : Fin 2 → ℝ) :
    realize m (∑ i, b i • g i) = synthesis m g b := by
  simp only [map_sum,map_smul,synthesis_apply]

set_option maxHeartbeats 700000 in
/-- A common pulse length and incoming neighborhood for a bounded family
of amplitudes. Only the reference datum v is used in the higher-order
estimate. The actual incoming velocity may have an arbitrarily large
high norm, provided it is close in Hᵐ. -/
theorem endpoint_close_near (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν : ℝ} (hν : 0 < ν) (v : SmoothField) (hv : v ∈ solenoidalFields)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ →
      ∀ (u : SmoothField) (b : Fin 2 → ℝ), u ∈ solenoidalFields →
        (∑ i, b i • g i) ∈ solenoidalFields →
        ‖realize m u - realize m v‖ < ρ → ‖synthesis (m+4) g b‖ ≤ M →
        ‖realize m ((ConstructedSmoothEvolution.smoothForce ν hν).curve u
          (family (∑ i, b i • g i) δ) δ) - (realize m v + synthesis m g b)‖ < ε := by
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  let B := max M ‖realize (m+4) v‖
  have hvB : ‖realize (m+4) v‖ ≤ B := le_max_right _ _
  have hB : 0 ≤ B := hM.trans (le_max_left _ _)
  obtain ⟨J,hJ⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    injectionPulse_contDiff.continuous.continuousOn
  let H := uniformHighBound (m+4) 0 (J*B) B
  have hH : 0 ≤ H := uniformHighBound_nonneg _ _ _ _
  let L := smallParameterThreshold (m+4) 0 (J*B) B
  have hL : 0 < L := smallParameterThreshold_pos _ _ _ _
  have he : 0 < ε/2 := by positivity
  obtain ⟨s,hs,hclose⟩ := endpoint_close m hν hB he
  obtain ⟨a,ha,hstable⟩ := ScaleContinuity.stable_uniform m hm g hν hL hH he
  refine ⟨min a (min L s),lt_min ha (lt_min hL hs),?_⟩
  intro δ hδ hδ' u b hu hf hu' hb
  have hδL : δ ≤ L := (hδ'.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδs : δ < s := (hδ'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  let f : SmoothField := ∑ i, b i • g i
  have hfB : ‖realize (m+4) f‖ ≤ B := by
    unfold f
    rw [realization_sum]
    exact hb.trans (le_max_left _ _)
  obtain ⟨w,hw⟩ := exists_trajectory m g hν hδ u hu b
  obtain ⟨z,hz,hstate⟩ := exists_trajectory_with_state (m+3) g hν hδ v hv b
  have hzH : ∀ t ∈ Icc 0 δ, ‖realize (m+3) (z.state t)‖ ≤ H := by
    intro t ht
    have ht' : t / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hδ.le,(div_le_one hδ).mpr ht.2⟩
    have h := high_bound (m+4) (by omega) D hν.le hδ hB hJ hδL v f hv hf hvB hfB
      (t/δ) ht'
    rw [mul_div_cancel₀ _ hδ.ne'] at h
    rw [hstate t ht,← lowerNat_realize (m+3) (m+4) (by omega)]
    exact (lowerNat_norm_le _ _ _ _).trans h
  have hadm := fun S => ScaleContinuity.admissible S
    (coeff_contDiff δ b).continuous (coeff_tsupport hδ b)
  have hpert := hstable hδ hδL w z _ _ (hadm _) (hadm _) hw hz hzH
    (by rw [lowerNat_realize]; exact hu'.trans_le (min_le_left _ _))
    (by simp) (by simpa using ha)
  rw [lowerNat_realize] at hpert
  have href := hclose δ hδ hδs v f hv hf hvB hfB
  have hsum := add_lt_add hpert href
  rw [add_halves] at hsum
  rw [← realization_sum]
  rw [← dist_eq_norm, ← dist_eq_norm] at hsum
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans_lt hsum

end ControlFoundations.SmoothPulseContinuity
