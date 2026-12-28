module
public import ControlFoundations.RelativeSlice
public import FlowAnalysis.RealCurl
public import ControlFoundations.PressureTestBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Approximation and curl in physical H¹ with arbitrary mean -/

@[expose] public noncomputable section
namespace SingleControl.WeakTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

/-- Physical H¹ with normalized Haar measure on the 2π-periodic torus. -/
abbrev H1 := PeriodRealSobolev.Space period_pos ((1 : ℕ) : ℝ)

/-- No constraint on the constant coefficient. -/
def V1 := {v : H1 | Velocity v.val}

def smooth : SmoothField →ₗ[ℝ] H1 :=
  (PeriodRealSobolev.rescale period_pos ((1 : ℕ) : ℝ)).toLinearMap.comp (realize 1)

abbrev test := MomentumPressure.physical

theorem smooth_val (v : SmoothField) : (smooth v).val = physical v :=
  realization_realize 1 v

theorem smooth_l2 (v : SmoothField) : toL2 (test v) = (smooth v).val :=
  (MomentumPressure.toL2_physical v).trans (smooth_val v).symm

theorem smooth_divergence {v : SmoothField} (hv : v ∈ solenoidalFields) :
    ∀ p, divergence (lift (test v)) p = 0 := by
  intro p
  rw [test,MomentumPressure.lift_physical]
  exact (PeriodDifferential.divergence_rescale period_pos v p).trans (hv _)

theorem continuous_val : Continuous (fun x : H1 => x.val) :=
  (PeriodRealSobolev.inclusion period_pos _ (Nat.cast_nonneg 1)).continuous

theorem smooth_norm (v : SmoothField) : ‖smooth v‖ = period * ‖realize 1 v‖ :=
  PeriodRealSobolev.norm_rescale _ _ _

theorem dense (x : H1) (hu : x ∈ V1) :
    ∃ a : ℕ → SmoothField, (∀ n, a n ∈ solenoidalFields) ∧
      Tendsto (fun n => smooth (a n)) atTop (𝓝 x) := by
  change Velocity x.val at hu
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
  have h := ((PeriodRealSobolev.rescale period_pos ((1 : ℕ) : ℝ)).continuous.tendsto y).comp hl
  rw [show PeriodRealSobolev.rescale period_pos ((1 : ℕ) : ℝ) y = x from
    PeriodRealSobolev.rescale_normalize _ _ _] at h
  exact ⟨a,ha,h⟩

/-- The physical curl written as (ω,0) in unit-cell coordinates. The inverse
period in normalize is precisely the derivative scaling. -/
def curl (x : H1) : TorusFourier.TorusL2 :=
  (SmoothVorticity.curlNat 0 (PeriodRealSobolev.normalize period_pos _ x)).val

theorem curl_continuous : Continuous curl := by
  exact (TorusSobolev.inclusion (0:ℕ) (Nat.cast_nonneg 0)).continuous.comp
    ((SmoothVorticity.curlNat 0).continuous.comp
      (PeriodRealSobolev.normalize period_pos ((1:ℕ):ℝ)).continuous)

theorem curl_smooth (v : SmoothField) :
    curl (smooth v) = (realize 0 (RealCurl.field v)).val := by
  change (SmoothVorticity.curlNat 0 (PeriodRealSobolev.normalize period_pos _
    (PeriodRealSobolev.rescale period_pos _ (realize 1 v)))).val = _
  rw [PeriodRealSobolev.normalize_rescale,RealCurl.realize_field]
  rfl

end SingleControl.WeakTorus
