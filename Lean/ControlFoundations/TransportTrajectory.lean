module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.TransportAvailability
public import ControlFoundations.ScaleContinuity

/-!
# Realizing the stationary return in the given actuator span

When the two forcing directions of a return are in the physical actuator
span, fixed coordinates for those directions give all the coefficients
explicitly. The coefficients vanish on neighborhoods of both endpoints,
and no endpoint replacement is needed in this case.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TransportTrajectory

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalActuatorCoefficients PhysicalControlWords PhysicalControlReachability
open PhysicalForcedReference ReturnClock TwoPulse TransportAvailability

def coeff (a b : Fin 2 → ℝ) (amp δ t : ℝ) : Fin 2 → ℝ :=
  (δ⁻¹)^2 • (deriv returnPulse (t/δ) • a) +
    δ⁻¹ • ((amp * injectionPulse (t/δ)) • b)

theorem coeff_smooth (a b : Fin 2 → ℝ) (amp δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (coeff a b amp δ) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv returnPulse) :=
    (contDiff_infty_iff_deriv.mp returnPulse_contDiff).2
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t/δ) := contDiff_id.div_const _
  exact (contDiff_const.fun_smul ((hd.comp ht).fun_smul contDiff_const)).add
    (contDiff_const.fun_smul ((contDiff_const.mul
      (injectionPulse_contDiff.comp ht)).fun_smul contDiff_const))

theorem coeff_support (a b : Fin 2 → ℝ) (amp : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (coeff a b amp δ) ⊆ Ioo 0 δ := by
  refine Subset.trans (closure_minimal (t := Icc (δ/8) (7*δ/8)) ?_ isClosed_Icc) ?_
  · intro t ht
    by_contra hn
    have htime : t/δ ∉ Icc (1/8 : ℝ) (7/8) := by
      intro h
      apply hn
      constructor
      · linarith [(le_div_iff₀ hδ).mp h.1]
      · linarith [(div_le_iff₀ hδ).mp h.2]
    have hb : injectionPulse (t/δ) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hh := injectionPulse_tsupport_subset h
      exact htime ⟨by linarith [hh.1], by linarith [hh.2]⟩
    apply ht
    simp only [coeff,hb,AuxiliaryForce.returnPulse_deriv_eq_zero_of_notMem htime,
      zero_smul,mul_zero,smul_zero,add_zero]
  · intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem coeff_force (g : Fin 2 → SmoothField) (Y Z : SmoothField)
    (a b : Fin 2 → ℝ) (ha : ∑ i, a i • g i = Y) (hb : ∑ i, b i • g i = Z)
    (amp δ t : ℝ) :
    field (family Y Z amp δ) t = ∑ i, coeff a b amp δ t i • g i := by
  change force Y Z amp δ t = _
  rw [← ha,← hb]
  simp only [force,coeff,Finset.smul_sum,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_smul,smul_smul,mul_assoc,Finset.sum_add_distrib]

/-- Realize the return with specified coordinates. In particular the
same coordinate choice works for every real amplitude. -/
theorem trajectory_of_coordinates (m : ℕ) (g : Fin 2 → SmoothField)
    {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (Y Z v : SmoothField)
    (hv : v ∈ solenoidalFields) (amp : ℝ) (a b : Fin 2 → ℝ)
    (ha : ∑ i, a i • g i = Y) (hb : ∑ i, b i • g i = Z) :
    ∃ w : Trajectory m ν (physicalSpan g) δ (realize m v)
        (realize m ((reference hν Y Z v hv amp δ).state δ)),
      ∀ t, w.force t = ∑ i, coeff a b amp δ t i • g i := by
  let F := family Y Z amp δ
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  let r : Arc m ν (physicalSpan g) δ (realize m v) (realize m (D.curve v F δ)) :=
    { duration_nonneg := hδ.le
      state := D.curve v F
      force := field F
      state_continuous := fun t ht =>
        (D.hasDerivAt v hv F m t ht.1).continuousAt.continuousWithinAt
      force_continuous := (field_contDiff F m).continuous.continuousOn
      state_divergence := fun t ht => D.divergence v hv F t ht.1
      force_mem := by
        intro t _
        rw [show F = family Y Z amp δ from rfl,coeff_force g Y Z a b ha hb]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      equation := fun t ht => D.hasDerivAt v hv F m t ht.1.le
      initial := by rw [D.initial]
      terminal := rfl }
  refine ⟨ofArc r,?_⟩
  intro t
  change field (family Y Z amp δ) (clamp δ t) = _
  rw [coeff_force g Y Z a b ha hb,
    SmoothTrajectory.clamp_coeff hδ _ (coeff_support a b amp hδ)]

/-- Smooth compactly supported controls in the specified pair realize the
exact nonlinear return endpoint whenever Y and Z lie in its physical span. -/
theorem exists_trajectory (m : ℕ) (g : Fin 2 → SmoothField)
    {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (Y Z v : SmoothField)
    (hv : v ∈ solenoidalFields) (amp : ℝ)
    (hY : Y ∈ physicalSpan g) (hZ : Z ∈ physicalSpan g) :
    ∃ w : Trajectory m ν (physicalSpan g) δ (realize m v)
        (realize m ((reference hν Y Z v hv amp δ).state δ)),
      ∃ c : ℝ → Fin 2 → ℝ, IsAdmissible δ w.switches c ∧
        ContDiff ℝ (⊤ : ℕ∞) c ∧ tsupport c ⊆ Ioo 0 δ ∧
        (∀ t, w.force t = ∑ i, c t i • g i) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hY
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hZ
  obtain ⟨w,hw⟩ := trajectory_of_coordinates m g hν hδ Y Z v hv amp a b ha hb
  have hd := coeff_smooth a b amp δ
  have hs := coeff_support a b amp hδ
  exact ⟨w,_,ScaleContinuity.admissible _ hd.continuous hs,hd,hs,hw⟩

end ControlFoundations.TransportTrajectory
