module
public import SingleControl.PeriodicBalanceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact cancellation and curl energy for rough periodic fields -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

open PhysicalLadyzhenskaya
private theorem dissipation_physical (u : SmoothField) :
    dissipation (physical u) = PhysicalLadyzhenskaya.gradientEnergy u := by
  let w := PeriodGeometry.rescale period_pos u
  change dissipation (PeriodL2.smooth period_pos w) = _
  rw [SobolevNorm.dissipation_smooth,
    ← (PeriodL2.pullback period_pos).norm_map
      (PeriodL2.smooth period_pos (PeriodEnergyBalance.coordinateField w 0)),
    ← (PeriodL2.pullback period_pos).norm_map
      (PeriodL2.smooth period_pos (PeriodEnergyBalance.coordinateField w 1)),
    PeriodEnergyBalance.coordinateL2_normalize, PeriodEnergyBalance.coordinateL2_normalize]
  dsimp only [w]
  rw [(PeriodGeometry.rescale period_pos).symm_apply_apply]
  rfl


theorem curl_diagonal (u : SmoothField) (hu : u ∈ solenoidalFields) :
    curlPair (smooth u) (smooth u) = dissipation (physical u) := by
  rw [curlPair,← stokes_curl u u hu,dissipation_physical]
  exact PhysicalEnergy.viscousSobolev_dissipation 0 u (RealSmoothSobolev.smooth u) (periodic u)

theorem dissipation_h1 (v : H1) : dissipation v.val = ‖v‖^2 - ‖v.val‖^2 := by
  have h := SobolevNorm.hsNorm_one_sq (SobolevNorm.memHs 1 v)
  rw [ForceBochner.norm_eq,mul_pow] at h
  rw [mul_left_cancel₀ (pow_ne_zero 2 period_pos.ne') h]
  exact (add_sub_cancel_left _ _).symm

theorem curl_energy (z : V1) : curlPair z.val z.val = dissipation z.val.val := by
  obtain ⟨a,ha,hl⟩ := dense z.val z.property
  have hc := (curl_continuous.tendsto _).comp hl
  have hg := Complex.continuous_re.continuousAt.tendsto.comp (hc.inner (𝕜 := ℂ) hc)
  have hv := (continuous_val.tendsto _).comp hl
  rw [dissipation_h1]
  apply tendsto_nhds_unique hg
  apply ((hl.norm.pow 2).sub (hv.norm.pow 2)).congr'
  filter_upwards with n
  change ‖smooth (a n)‖^2 - ‖(smooth (a n)).val‖^2 = curlPair (smooth (a n)) (smooth (a n))
  rw [← dissipation_h1,smooth_val,curl_diagonal _ (ha n)]

theorem smooth_cancel (u : SmoothField) (hu : u ∈ solenoidalFields) :
    transport (physical u) (test u) = 0 := by
  let w := PeriodGeometry.rescale period_pos u
  have hd : ∀ p, PhysicalStress.divergence w p = 0 :=
    fun p => (PeriodDifferential.divergence_rescale period_pos u p).trans (hu _)
  have h := TestTransport.skew w w w hd
  have he := TestTransport.identity w w hd
  have hz : pairing (TestTransport.S (PeriodControl.transportField w w)) (TestTransport.S w) = 0 :=
    by linarith
  exact he.trans (by rw [show pairing (PeriodL2.smooth period_pos (PeriodControl.transportField w w))
    (PeriodL2.smooth period_pos w) = 0 from hz,neg_zero])

private theorem smooth_mem (u : SmoothField) (hu : u ∈ solenoidalFields) :
    smooth u ∈ V1 := by
  change Velocity (smooth u).val
  rw [← smooth_l2]
  exact SmoothTargetReduction.smooth_velocity (MomentumPressure.smooth_physical _) (smooth_divergence hu)

private theorem cancellation_bound (z : V1) (v : SmoothField) :
    |transport z.val.val (test v)| ≤ factor * ‖z.val‖^2 * dist (smooth v) z.val := by
  obtain ⟨a,ha,hl⟩ := dense z.val z.property
  apply le_of_tendsto_of_tendsto (transport_tendsto v hl).abs
    ((tendsto_const_nhds.mul (hl.norm.pow 2)).mul (tendsto_const_nhds.dist hl))
  filter_upwards with n
  have he := stress_distance ⟨smooth (a n),smooth_mem _ (ha n)⟩ v (a n)
  simp only [smooth_val,smooth_cancel _ (ha n),Real.dist_eq,sub_zero] at he
  exact he

theorem stress_cancel (z : V1) : stress z z = 0 := by
  obtain ⟨a,_,hl⟩ := dense z.val z.property
  have hh := (hl.dist (tendsto_const_nhds (x := z.val))).const_mul (factor * ‖z.val‖^2)
  rw [dist_self,mul_zero] at hh
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto (stress_limit z z a hl).abs hh
    (.of_forall fun n => cancellation_bound z (a n)))

theorem diagonal (ν : ℝ) (g : L2) (z : V1) :
    rhs ν z g z = pairing g z.val.val - ν * dissipation z.val.val := by
  rw [rhs,curl_energy,stress_cancel,add_zero]

end SingleControl.PeriodicBalance
