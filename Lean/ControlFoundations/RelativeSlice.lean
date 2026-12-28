module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RelativeSmoothComparison

/-!
# Weak–strong comparison at an energy-class time slice

Smooth solenoidal approximants converge in H¹. Parseval identifies
dissipation with the difference of the squared H¹ and L² norms, so it too
passes to the limit. The remaining nonlinear term tests the quadratic
flux against the smooth reference velocity and is continuous already on L².
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set Filter FlowAnalysis Registry PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open ForcedEnergyEstimate (rate)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

private abbrev H1 := PeriodRealSobolev.Space period_pos ((1 : ℕ) : ℝ)

private theorem dissipation_continuous :
    Continuous (fun x : H1 => dissipation x.val) := by
  have he : (fun x : H1 => dissipation x.val) =
      (fun x : H1 => ‖x‖ ^ 2 - ‖x.val‖ ^ 2) := by
    funext x
    have h := SobolevNorm.hsNorm_one_sq (SobolevNorm.memHs 1 x)
    rw [ForceBochner.norm_eq, mul_pow] at h
    have h' := mul_left_cancel₀ (pow_ne_zero 2 period_pos.ne') h
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h'.symm)
  rw [he]
  exact (continuous_norm.pow 2).sub
    ((PeriodRealSobolev.inclusion period_pos _ (Nat.cast_nonneg 1)).continuous.norm.pow 2)

private theorem approx_H1 (x : H1) (hu : Velocity x.val) :
    ∃ a : ℕ → SmoothField, (∀ n, a n ∈ solenoidalFields) ∧
      Tendsto (fun n => physical (a n)) atTop (𝓝 x.val) ∧
      Tendsto (fun n => dissipation (physical (a n))) atTop (𝓝 (dissipation x.val)) := by
  let y := PeriodRealSobolev.normalize period_pos ((1 : ℕ) : ℝ) x
  have hr := PeriodRoughControlFamilies.normalize_isReal period_pos _ x hu.1
  have hd := PeriodRoughControlFamilies.normalize_isWeaklySolenoidal period_pos _ x
    (weaklySolenoidal_period hu.2)
  obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a ha _ he using fun n =>
    RealOrderTargetDensity.exists_smooth_approximation _ y hr hd _ (hε n)
  have hl : Tendsto (fun n => realize 1 (a n)) atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
    rw [dist_comm, dist_eq_norm, ← RealOrderPhysicalTrajectories.realizeReal_nat]
    exact (he n).trans hn
  let z := fun n => PeriodRealSobolev.rescale period_pos ((1 : ℕ) : ℝ) (realize 1 (a n))
  have hz : Tendsto z atTop (𝓝 x) := by
    have h := ((PeriodRealSobolev.rescale period_pos ((1 : ℕ) : ℝ)).continuous.tendsto y).comp hl
    rw [show PeriodRealSobolev.rescale period_pos ((1 : ℕ) : ℝ) y = x from
      PeriodRealSobolev.rescale_normalize _ _ _] at h
    exact h
  have hval : (fun n => physical (a n)) = fun n => (z n).val :=
    funext fun n => (realization_realize 1 (a n)).symm
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hval]
    exact ((PeriodRealSobolev.inclusion period_pos _ (Nat.cast_nonneg 1)).continuous.tendsto x).comp hz
  · have hval' : (fun n => dissipation (physical (a n))) =
        fun n => dissipation (z n).val :=
      funext fun n => congrArg dissipation (congrFun hval n)
    rw [hval']
    exact (dissipation_continuous.tendsto x).comp hz

private theorem tested_continuous (ν : ℝ) (f : L2) (φ : C(Torus, Registry.Plane))
    (hφ : IsSmooth φ) : Continuous (fun u => testedRHS ν u f φ) :=
  (continuous_const.sub (continuous_const.mul (WeakLimit.continuous_diffusion φ hφ))).add
    (WeakLimit.continuous_transport φ hφ)

/-- The energy inequality uses the H¹ norm of the reference only.
The velocity on the weak side need only be solenoidal and in H¹. -/
theorem relative_pointwise {ν T : ℝ} (hν : 0 < ν) (_hT : 0 < T)
    (v : Reference (ν / period ^ 2) T) {s : ℝ} (hs : s ∈ Ioo 0 T)
    {u : L2} (hu : Velocity u) (hreg : MemHs 1 u) (f : L2) :
    2 * (pairing f u - ν * dissipation u + pairing (drive v s) (velocity v s) -
      ν * dissipation (velocity v s) - testedRHS ν u f (testV v s) -
        pairing u (deriv (velocity v) s)) ≤
      (2 + 2 * (ν / period ^ 2) + rate (ν / period ^ 2) * ‖realize 1 (v.state s)‖ ^ 2) *
        ‖u - velocity v s‖ ^ 2 + ‖f - drive v s‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := (SobolevNorm.memHs_iff 1 _).mp hreg
  obtain ⟨a, ha, hl, hd⟩ := approx_H1 x hu
  have hp : Continuous (fun w => pairing f w) :=
    Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ) continuous_id)
  have hq : Continuous (fun w => pairing w (deriv (velocity v) s)) :=
    Complex.continuous_re.comp (continuous_id.inner (𝕜 := ℂ) continuous_const)
  have ht := tested_continuous ν f _ (testV_smooth v s)
  have h1 := (hp.tendsto _).comp hl
  have h2 := (ht.tendsto _).comp hl
  have h3 := (hq.tendsto _).comp hl
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (((((h1.sub (tendsto_const_nhds.mul hd)).add
      tendsto_const_nhds).sub tendsto_const_nhds).sub h2).sub h3))
    ((tendsto_const_nhds.mul ((hl.sub tendsto_const_nhds).norm.pow 2)).add
      tendsto_const_nhds) ?_
  exact Eventually.of_forall fun n => relative_smooth hν v (mem_Icc_of_Ioo hs) _ (ha n) f

end ControlFoundations.EnergyComparison
