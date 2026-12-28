module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothPulseBound
public import ControlFoundations.SmoothTrajectory

/-!
# Smooth direct controls on a common short interval

The high-order estimate gives one admissible upper bound for δ for
every pair of physical fields in the specified bounded set. The
trajectory and its coefficients come from the physical equation.
Only the norm measuring the endpoint changes with m.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothPulseEstimate

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalControlReachability PhysicalForcedReference PhysicalActuatorCoefficients
open PhysicalControlWords ReturnClock HigherEnergyEvolution PhysicalPulseBounds

/-- Uniform approximation of the translation by f under the smooth impulse. -/
theorem endpoint_close (m : ℕ) {ν : ℝ} (hν : 0 < ν) {M ε : ℝ} (hM : 0 ≤ M)
    (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ v f : SmoothField, v ∈ solenoidalFields → f ∈ solenoidalFields →
        ‖realize (m+4) v‖ ≤ M → ‖realize (m+4) f‖ ≤ M →
        ‖realize m ((ConstructedSmoothEvolution.smoothForce ν hν).curve v (family f δ) δ)
          - (realize m v + realize m f)‖ < ε := by
  obtain ⟨J,hJ⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    injectionPulse_contDiff.continuous.continuousOn
  let C := residualConstant m ν (uniformHighBound (m+4) 0 (J*M) M)
  have hC : 0 ≤ C := residualConstant_nonneg m hν.le (uniformHighBound_nonneg _ _ _ _)
  have hCp : 0 < C+1 := by positivity
  refine ⟨min (smallParameterThreshold (m+4) 0 (J*M) M) (ε/(C+1)),
    lt_min (smallParameterThreshold_pos _ _ _ _) (div_pos hε hCp),?_⟩
  intro δ hδ hs v f hv hf hvM hfM
  apply (endpoint_error m (m+4) (by omega) (by omega)
    (ConstructedSmoothEvolution.smoothForce ν hν) hν.le hδ hM hJ
    (hs.le.trans (min_le_left _ _)) v f hv hf hvM hfM).trans_lt
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_lt
    ((lt_div_iff₀ hCp).mp (hs.trans_le (min_le_right _ _)))

def coeff (δ : ℝ) (b : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ := scalar δ t • b

theorem coeff_contDiff (δ : ℝ) (b : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (coeff δ b) :=
  (scalar_contDiff δ).fun_smul contDiff_const

theorem coeff_tsupport {δ : ℝ} (hδ : 0 < δ) (b : Fin 2 → ℝ) :
    tsupport (coeff δ b) ⊆ Ioo 0 δ := by
  refine Subset.trans (closure_minimal (t := Icc ((3/8)*δ) ((5/8)*δ)) ?_ isClosed_Icc) ?_
  · intro t ht
    have hn : injectionPulse (t/δ) ≠ 0 := by
      intro h
      apply ht
      rw [coeff,scalar,h,mul_zero,zero_smul]
    have hs := injectionPulse_support_subset hn
    exact ⟨(lt_div_iff₀ hδ).mp hs.1 |>.le, (div_lt_iff₀ hδ).mp hs.2 |>.le⟩
  · intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem pulse_eq (g : Fin 2 → SmoothField) (δ : ℝ) (b : Fin 2 → ℝ) (t : ℝ) :
    field (family (∑ i, b i • g i) δ) t = ∑ i, coeff δ b t i • g i := by
  simp only [field_family, Finset.smul_sum, coeff, Pi.smul_apply, smul_eq_mul, smul_smul]

/-- The same solution curve at every order, with genuine coefficients
that vanish near both endpoints. -/
theorem exists_trajectory_with_state (m : ℕ) (g : Fin 2 → SmoothField)
    {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (v : SmoothField)
    (hv : v ∈ solenoidalFields) (b : Fin 2 → ℝ) :
    ∃ w : Trajectory m ν (physicalSpan g) δ (realize m v)
        (realize m ((ConstructedSmoothEvolution.smoothForce ν hν).curve v
          (family (∑ i, b i • g i) δ) δ)),
      (∀ t, w.force t = ∑ i, coeff δ b t i • g i) ∧
      (∀ t ∈ Icc 0 δ, w.state t = (ConstructedSmoothEvolution.smoothForce ν hν).curve v
        (family (∑ i, b i • g i) δ) t) := by
  let F := family (∑ i, b i • g i) δ
  let D := ConstructedSmoothEvolution.smoothForce ν hν
  let a : Arc m ν (physicalSpan g) δ (realize m v) (realize m (D.curve v F δ)) :=
    { duration_nonneg := hδ.le
      state := D.curve v F
      force := field F
      state_continuous := fun t ht =>
        (D.hasDerivAt v hv F m t ht.1).continuousAt.continuousWithinAt
      force_continuous := (field_contDiff F m).continuous.continuousOn
      state_divergence := fun t ht => D.divergence v hv F t ht.1
      force_mem := by
        intro t _
        rw [show F = family (∑ i, b i • g i) δ from rfl,pulse_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      equation := fun t ht => D.hasDerivAt v hv F m t ht.1.le
      initial := by rw [D.initial]
      terminal := rfl }
  refine ⟨ofArc a,?_,?_⟩
  · intro t
    change field (family (∑ i, b i • g i) δ) (clamp δ t) = _
    rw [pulse_eq,SmoothTrajectory.clamp_coeff hδ _ (coeff_tsupport hδ b)]
  · intro t ht
    change D.curve v F (clamp δ t) = D.curve v F t
    rw [clamp_eq ht]

theorem exists_trajectory (m : ℕ) (g : Fin 2 → SmoothField)
    {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (v : SmoothField)
    (hv : v ∈ solenoidalFields) (b : Fin 2 → ℝ) :
    ∃ w : Trajectory m ν (physicalSpan g) δ (realize m v)
        (realize m ((ConstructedSmoothEvolution.smoothForce ν hν).curve v
          (family (∑ i, b i • g i) δ) δ)),
      ∀ t, w.force t = ∑ i, coeff δ b t i • g i := by
  obtain ⟨w,hw,_⟩ := exists_trajectory_with_state m g hν hδ v hv b
  exact ⟨w,hw⟩

end ControlFoundations.SmoothPulseEstimate
