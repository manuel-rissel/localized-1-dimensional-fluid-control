module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SolutionLimit
public import ControlFoundations.ForcedWindow
public import ControlFoundations.ForcedEnergyEstimate

/-!
# Approximation of data and change of period for the forced energy problem

We keep the physical force unprojected. Convergence in the physical L²
norm gives precisely the Cauchy property used in the unit-cell comparison.
In the opposite direction we track both factors of the period in the
unnormalized Sobolev norm.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyApproximation

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalPhaseSpace PhysicalForcedReference
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {T : ℝ} {r : ℕ} {f : ℝ → L2}

theorem initial_sequence {x : L2} (hx : Velocity x) :
    ∃ v : ℕ → SmoothField, (∀ n, v n ∈ solenoidalFields) ∧
      Tendsto (fun n => physical (v n)) atTop (𝓝 x) := by
  obtain ⟨a,_,ha,ha'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose v hv _ he using fun n => exists_same_mean x hx (a n) (ha n)
  refine ⟨v,hv,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [ha'.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm,dist_eq_norm]
  exact (he n).trans hn

theorem norm_physical (v w : SmoothField) :
    ‖physical v - physical w‖ = period * ‖(realize 0 v).val - (realize 0 w).val‖ := by
  rw [norm_sub_unitState,unitState_physical,unitState_physical,
    SobolevScale.norm_zero_eq_underlying]
  rw [← map_sub,RealOrderPhysicalTrajectories.realizeReal_underlying]
  rw [← show (realize 0 (v-w)).val = (realize 0 v).val - (realize 0 w).val by rw [map_sub]; rfl,
    PhysicalSobolevLowering.realize_underlying]

theorem hs_physical (r : ℕ) (v w : SmoothField) :
    hsNorm r (physical v - physical w) = period ^ 2 * ‖realize r v - realize r w‖ := by
  let z := PeriodRealSobolev.rescale period_pos (r:ℝ) (realize r v - realize r w)
  have h : z.val = physical v - physical w := by
    change realization r (realize r v - realize r w) = _
    rw [map_sub,realization_realize,realization_realize]
  rw [← h,ForceBochner.norm_eq]
  dsimp only [z]
  rw [PeriodRealSobolev.norm_rescale,← mul_assoc,pow_two]

theorem memLp_data (hf : MemL2Hs r T f) :
    MemLp f 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  apply hv.mono hf.1
  filter_upwards [he] with t ht
  rw [← ht]
  exact PeriodRealSobolev.underlying_norm_le _ (Nat.cast_nonneg _) _

theorem memLp_family (T : ℝ) (F : Family) :
    MemLp (fun t => physical (field F t)) 2 (volume.restrict (Icc 0 T)) := by
  have h := ForcedWindow.prescribed_indicator 0 T 0 F MeasurableSet.univ
  simpa only [indicator_univ,sub_zero] using memLp_data h.1

theorem initial_cauchy (v : ℕ → SmoothField) {x : L2}
    (h : Tendsto (fun n => physical (v n)) atTop (𝓝 x)) :
    CauchySeq (fun n => (realize 0 (v n)).val) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq _ (mul_pos period_pos hε)
  refine ⟨N,fun n hn k hk => ?_⟩
  have h' := hN n hn k hk
  rw [dist_eq_norm,norm_physical] at h'
  rw [dist_eq_norm]
  exact (mul_lt_mul_iff_right₀ period_pos).mp h'

theorem force_cauchy (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (F : ℕ → Family)
    (h : Tendsto (fun n => ∫ t in Icc 0 T, ‖physical (field (F n) t) - f t‖ ^ 2)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc (0:ℝ) T, ‖(realize 0 (field (F n) s)).val -
        (realize 0 (field (F k) s)).val‖ ^ 2) < ε := by
  let H n := memLp_family T (F n)
  have hc := (EnergyLimit.tendsto_toLp H hf h le_rfl).cauchySeq
  intro ε hε
  have hp := sq_pos_of_pos period_pos
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc _ (Real.sqrt_pos.mpr (mul_pos hp hε))
  refine ⟨N,fun n hn k hk => ?_⟩
  have h' := hN n hn k hk
  rw [dist_eq_norm,← MemLp.toLp_sub,← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_pos hp hε).le,EnergyLimit.norm_sq] at h'
  simp only [Pi.sub_apply,norm_physical,mul_pow,integral_const_mul] at h'
  exact (mul_lt_mul_iff_right₀ hp).mp h'

end ControlFoundations.EnergyApproximation
