module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughWeakTimeIntegral
public import FlowAnalysis.FiniteSwitchCalculus

@[expose] public section

/-!
# Actual energy balance across rough initial time and finite switches

The energy derivative follows from the actual L2 equation. Its upper bound
uses only the compact L2 state bound and the bounded physical force.
Automatic integrability of a one-sided bounded derivative across finitely
many exceptions supplies the exact energy balance and integrable viscous
dissipation. These are properties of every existing trajectory witness,
not assumptions of a new solution interface.
-/

noncomputable section

namespace FlowAnalysis.RoughEnergyBalance

open Set Filter MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalStress PhysicalQuadratic PhysicalEnergy PhysicalEnergyEvolution
open PhysicalSobolevLowering CoreTransportSobolev ViscousProfiles
open TorusSmooth SobolevLens TorusLaplacian
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {r ν T : ℝ} {E : Submodule ℝ SmoothField}
  {x : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r}
  (w : RoughPhysicalTrajectories.Trajectory r ν E T x y)

def energy (t : ℝ) : ℝ := ‖(w.state t).val‖ ^ 2

def power (t : ℝ) : ℝ :=
  2 * (inner ℂ (realize 0 (w.force t)).val (w.state t).val).re

/-- Sum of the two actual spatial derivative L2 energies. -/
def dissipation (t : ℝ) : ℝ :=
  ‖coordinateL2 (ofPeriodicPlanar (w.smoothState t) (smooth _) (periodic _)) 0‖ ^ 2 +
    ‖coordinateL2 (ofPeriodicPlanar (w.smoothState t) (smooth _) (periodic _)) 1‖ ^ 2

def energyDerivative (t : ℝ) : ℝ := power w t - 2 * ν * dissipation w t

theorem energy_continuous : Continuous (energy w) :=
  (((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp
    w.state_continuous).norm).pow 2

theorem dissipation_nonneg (t : ℝ) : 0 ≤ dissipation w t := by
  unfold dissipation
  positivity

theorem energy_hasDerivAt {t : ℝ} (ht : t ∈ Ioo 0 T) (hs : t ∉ w.switches) :
    HasDerivAt (energy w) (energyDerivative w t) t := by
  have h := ((TorusSobolev.inclusion ((0 : ℕ) : ℝ)
    (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (RoughPhysicalTrajectories.state_hasDerivAt w ht hs)
  have he := norm_sq_hasDerivAt h
  change HasDerivAt (energy w)
    (2 * (inner ℂ (PhysicalControlReachability.rhs 0 ν (w.smoothState t) (w.force t)).val
      (w.state t).val).re) t at he
  convert he using 1
  dsimp [energyDerivative, power]
  rw [← w.state_matches t ht.1]
  change _ = 2 * (inner ℂ
    ((projection ((0 : ℕ) : ℝ) (realize 0 (w.force t))).val -
      ν • (viscousSobolev 0 (w.smoothState t) (smooth _) (periodic _)).val -
      (selfConvection 0 (w.smoothState t) (smooth _) (periodic _)).val)
    (realize 0 (w.smoothState t)).val).re
  rw [inner_sub_left, inner_sub_left, Complex.sub_re, Complex.sub_re,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul]
  have hc := selfConvection_inner_zero 0 (w.smoothState t) (smooth _) (periodic _)
    (w.state_divergence t ht.1)
  change inner ℂ (selfConvection 0 (w.smoothState t) (smooth _) (periodic _)).val
    (realize 0 (w.smoothState t)).val = 0 at hc
  rw [hc, Complex.zero_re, sub_zero]
  have hp : inner ℂ (projection ((0 : ℕ) : ℝ) (realize 0 (w.force t))).val
      (realize 0 (w.smoothState t)).val =
    inner ℂ (realize 0 (w.force t)).val (realize 0 (w.smoothState t)).val := by
    change inner ℂ (leray _) (physicalL2 (w.smoothState t) (smooth _) (periodic _)) = _
    rw [leray_self_adjoint,
      TorusSolenoidal.leray_ofPeriodicPlanar_of_divergence_zero (w.smoothState t)
        (smooth _) (periodic _) (w.state_divergence t ht.1)]
    simp only [realize_underlying]
  rw [hp]
  have hv := viscousSobolev_dissipation 0 (w.smoothState t) (smooth _) (periodic _)
  change (inner ℂ (viscousSobolev 0 (w.smoothState t) (smooth _) (periodic _)).val
    (realize 0 (w.smoothState t)).val).re = dissipation w t at hv
  rw [hv]
  simp only [realize_apply]
  ring

theorem exists_state_force_bound : ∃ M F : ℝ, 0 ≤ M ∧ 0 ≤ F ∧
    (∀ t ∈ Icc 0 T, ‖(w.state t).val‖ ≤ M) ∧
    (∀ t, ‖(realize 0 (w.force t)).val‖ ≤ F) := by
  have hc : Continuous (fun t => (w.state t).val) :=
    (TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp w.state_continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨F, hF, hbF⟩ := w.force_bounded
  refine ⟨max 0 M, F, le_max_left _ _, hF,
    fun t ht => (hM t ht).trans (le_max_right _ _), ?_⟩
  intro t
  calc
    _ = ‖(RealOrderPhysicalTrajectories.realizeReal r (w.force t)).val‖ := by
      rw [realize_underlying, RealOrderPhysicalTrajectories.realizeReal_underlying]
    _ ≤ ‖RealOrderPhysicalTrajectories.realizeReal r (w.force t)‖ :=
      underlying_norm_le w.order_nonneg _
    _ ≤ F := hbF t

theorem power_stronglyMeasurable : StronglyMeasurable (power w) := by
  let : SecondCountableTopologyEither ℝ TorusL2 := ⟨Or.inl inferInstance⟩
  have hf : StronglyMeasurable (fun t => (realize 0 (w.force t)).val) := by
    have h := (TorusSobolev.inclusion r w.order_nonneg).continuous.comp_stronglyMeasurable
      w.force_measurable
    change StronglyMeasurable (fun t =>
      (RealOrderPhysicalTrajectories.realizeReal r (w.force t)).val) at h
    simpa only [realize_underlying, RealOrderPhysicalTrajectories.realizeReal_underlying] using h
  have hu : StronglyMeasurable (fun t => (w.state t).val) :=
    ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp
      w.state_continuous).stronglyMeasurable
  have hi : StronglyMeasurable (fun t =>
      inner ℂ (realize 0 (w.force t)).val (w.state t).val) := hf.inner hu
  exact (Complex.continuous_re.comp_stronglyMeasurable hi).const_mul 2

theorem power_intervalIntegrable : IntervalIntegrable (power w) volume 0 T := by
  obtain ⟨M, F, hM, hF, hbM, hbF⟩ := exists_state_force_bound w
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mpr
  have hc : IntegrableOn (fun _ : ℝ => 2 * F * M) (Icc 0 T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  apply hc.mono' (power_stronglyMeasurable w).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, power, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left (PhysicalEnergyEvolution.abs_real_inner_le_norm _ _)
    (by norm_num : (0 : ℝ) ≤ 2)).trans
  calc
    _ ≤ 2 * (F * M) := by gcongr; exact hbF t; exact hbM t ht
    _ = _ := by ring

theorem energyDerivative_upper_bound (hν : 0 ≤ ν) : ∃ K : ℝ,
    ∀ t ∈ Ioo 0 T, energyDerivative w t ≤ K := by
  obtain ⟨M, F, hM, hF, hbM, hbF⟩ := exists_state_force_bound w
  refine ⟨2 * F * M, fun t ht => ?_⟩
  have hd : 0 ≤ 2 * ν * dissipation w t :=
    mul_nonneg (mul_nonneg (by norm_num) hν) (dissipation_nonneg w t)
  calc
    energyDerivative w t ≤ power w t := sub_le_self _ hd
    _ ≤ 2 * (‖(realize 0 (w.force t)).val‖ * ‖(w.state t).val‖) := by
      unfold power
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (PhysicalEnergyEvolution.abs_real_inner_le_norm _ _)) (by norm_num)
    _ ≤ 2 * (F * M) := by gcongr; exact hbF t; exact hbM t ⟨ht.1.le, ht.2.le⟩
    _ = _ := by ring

theorem energyDerivative_intervalIntegrable (hν : 0 ≤ ν) :
    IntervalIntegrable (energyDerivative w) volume 0 T := by
  obtain ⟨K, hK⟩ := energyDerivative_upper_bound w hν
  exact FiniteSwitchCalculus.intervalIntegrable_derivative_of_upper_bound w.switches
    w.duration_pos.le (energy_continuous w).continuousOn
    (fun t ht hs => energy_hasDerivAt w ht hs) (fun t ht _ => hK t ht)

/-- The dissipative term is integrable by the equation and one-sided energy
bound; its integrability is not included in the trajectory definition. -/
theorem viscousLoss_intervalIntegrable (hν : 0 ≤ ν) :
    IntervalIntegrable (fun t => 2 * ν * dissipation w t) volume 0 T := by
  have h := (power_intervalIntegrable w).sub (energyDerivative_intervalIntegrable w hν)
  simpa only [energyDerivative, sub_sub_cancel] using h

theorem dissipation_intervalIntegrable (hν : 0 < ν) :
    IntervalIntegrable (dissipation w) volume 0 T := by
  have h := (viscousLoss_intervalIntegrable w hν.le).const_mul (2 * ν)⁻¹
  convert h using 1
  funext t
  rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hν.ne'), one_mul]

/-- Exact L2 energy balance from the rough initial trace to every terminal
time, crossing each finite switching time. The dissipation is the actual
sum of the spatial derivative L2 energies. -/
theorem energy_balance (hν : 0 ≤ ν) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy w t + 2 * ν * (∫ q in (0 : ℝ)..t, dissipation w q) =
      ‖x.val‖ ^ 2 + ∫ q in (0 : ℝ)..t, power w q := by
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le ht.1, uIcc_of_le w.duration_pos.le]
    exact Icc_subset_Icc le_rfl ht.2
  have hi := (energyDerivative_intervalIntegrable w hν).mono_set hsub
  have hp := (power_intervalIntegrable w).mono_set hsub
  have hd := (viscousLoss_intervalIntegrable w hν).mono_set hsub
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (energy w) (energyDerivative w) ht.1 w.switches.finite_toSet.countable
    (energy_continuous w).continuousOn
    (fun q hq => energy_hasDerivAt w ⟨hq.1.1, lt_of_lt_of_le hq.1.2 ht.2⟩ hq.2) hi
  simp only [energyDerivative] at h
  rw [intervalIntegral.integral_sub hp hd, intervalIntegral.integral_const_mul] at h
  have hzero : energy w 0 = ‖x.val‖ ^ 2 := by rw [energy, w.initial]
  rw [hzero] at h
  linarith

theorem dissipation_integrableOn (hν : 0 < ν) :
    IntegrableOn (dissipation w) (Icc 0 T) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mp
    (dissipation_intervalIntegrable w hν)

theorem energy_integrableOn : IntegrableOn (energy w) (Icc 0 T) :=
  (energy_continuous w).continuousOn.integrableOn_compact isCompact_Icc

end FlowAnalysis.RoughEnergyBalance
