module
public import SingleControl.WeakTorusCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Physical stress on smooth tests and its H¹ bound -/

@[expose] public noncomputable section
namespace SingleControl.WeakTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

open PhysicalEnergyEvolution (real_inner_symm)
open PhysicalLadyzhenskaya LadyzhenskayaEnergyComparison
private theorem scaled_pair (z : TorusSobolev.Sobolev ((0 : ℕ) : ℝ)) (v : SmoothField) :
    pairing (realization 0 z) (physical v) =
      period ^ 2 * (inner ℂ z.val (realize 0 v).val).re := by
  have h := PeriodWeakTimeIntegral.testPair_rescale period_pos v z
  rw [WeakTest.test_eq, RoughWeakTimeIntegral.testPair_apply, real_inner_symm] at h
  exact h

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

private theorem transport_rescale (u v : SmoothField) :
    PeriodL2.smooth period_pos (PeriodControl.transportField
      (PeriodGeometry.rescale period_pos u) (PeriodGeometry.rescale period_pos v)) =
      physical (PhysicalTranslatedControl.transportField u v) := by
  apply (PeriodL2.pullback period_pos).injective
  unfold physical
  rw [PeriodL2.pullback_smooth period_pos _ 0, PeriodL2.pullback_smooth period_pos _ 0]
  change (realize 0 (PeriodGeometry.pullback period_pos (PeriodControl.transportField
    (PeriodGeometry.rescale period_pos u) (PeriodGeometry.rescale period_pos v)))).val =
    (realize 0 (PeriodGeometry.pullback period_pos (PeriodGeometry.rescale period_pos
      (PhysicalTranslatedControl.transportField u v)))).val
  rw [PeriodControl.pullback_transport_rescale, PeriodGeometry.pullback_rescale]

private theorem strong_form (u v : SmoothField) (hu : u ∈ solenoidalFields) :
    transport (physical u) (test v) =
      -pairing (physical (PhysicalTranslatedControl.transportField u u)) (physical v) := by
  rw [← transport_rescale]
  exact TestTransport.identity (PeriodGeometry.rescale period_pos u)
    (PeriodGeometry.rescale period_pos v)
    (fun p => (PeriodDifferential.divergence_rescale period_pos u p).trans (hu _))

theorem stress_identity (u v : SmoothField) (hu : u ∈ solenoidalFields) :
    transport (physical u) (test v) =
      period ^ 2 * ∫ p in PhysicalEnergy.unitCell,
        PhysicalEnergy.dot (PhysicalStress.transport u v p) ((u : Registry.Plane → Registry.Plane) p) := by
  have hs := TestTransport.skew (PeriodGeometry.rescale period_pos u)
    (PeriodGeometry.rescale period_pos v) (PeriodGeometry.rescale period_pos u)
    (fun p => (PeriodDifferential.divergence_rescale period_pos u p).trans (hu _))
  unfold TestTransport.S at hs
  rw [transport_rescale, transport_rescale] at hs
  let w := PhysicalTranslatedControl.transportField u v
  calc
    _ = pairing (physical w) (physical u) := (strong_form u v hu).trans hs.symm
    _ = _ := by
      rw [← realization_realize 0 w, scaled_pair]
      exact congrArg (period^2 * ·) (PhysicalEnergy.physicalL2_inner_re w u
        (RealSmoothSobolev.smooth w) (RealSmoothSobolev.smooth u) (periodic w) (periodic u))

theorem gradient_bound (v : SmoothField) :
    gradientEnergy v ≤ ‖smooth v‖ ^ 2 := by
  have h := SobolevNorm.hsNorm_one_sq (SobolevNorm.memHs 1 (smooth v))
  rw [ForceBochner.norm_eq,mul_pow,smooth_val,dissipation_physical] at h
  rw [mul_left_cancel₀ (pow_ne_zero 2 period_pos.ne') h]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem zero_bound (u : SmoothField) : ‖(realize 0 u).val‖ ≤ ‖smooth u‖ := by
  have h : ‖realize 0 u‖ = ‖(realize 0 u).val‖ := SobolevScale.norm_eq_underlying_of_order_zero (Nat.cast_zero) _
  have hp : 1 ≤ period := by unfold period; linarith [Real.pi_gt_three]
  rw [smooth_norm, ← h]
  exact (PhysicalFreeBounds.realize_norm_mono (show 0 ≤ 1 by decide) u).trans
    (le_mul_of_one_le_left (norm_nonneg _) hp)

private theorem scalar_bound {t c a b x z y : ℝ}
    (ht : t^2 ≤ 8*c*a*x^2*(x^2+b))
    (hc : 0 ≤ c) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : a ≤ y^2) (h₂ : b ≤ z^2) (h₃ : x ≤ z) :
    |t| ≤ Real.sqrt (16*c)*z^2*y := by
  have h₄ := pow_le_pow_left₀ hx h₃ 2
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = t ^ 2 := sq_abs t
    _ ≤ _ := ht
    _ ≤ 8*c*y^2*z^2*(z^2+z^2) := by gcongr
    _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring

def factor := period ^ 2 * Real.sqrt (16 * constant)

theorem factor_nonneg : 0 ≤ factor := by unfold factor; positivity

theorem stress_bound_smooth (u v : SmoothField) (hu : u ∈ solenoidalFields) :
    |transport (physical u) (test v)| ≤ factor * ‖smooth u‖^2 * ‖smooth v‖ := by
  have hb := scalar_bound (background_pairing_sq v u) constant_nonneg
    (gradientEnergy_nonneg v) (gradientEnergy_nonneg u) (norm_nonneg _) (norm_nonneg _)
    (gradient_bound v) (gradient_bound u) (zero_bound u)
  rw [stress_identity _ _ hu,abs_mul,abs_of_nonneg (sq_nonneg period)]
  unfold factor
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (sq_nonneg period)

private theorem sub_smooth (u v w : SmoothField) (hu : u ∈ solenoidalFields) :
    transport (physical u) (test (v-w)) =
      transport (physical u) (test v) - transport (physical u) (test w) := by
  rw [strong_form _ _ hu,strong_form _ _ hu,strong_form _ _ hu,physical_sub]
  unfold pairing
  rw [inner_sub_right,Complex.sub_re]
  ring

theorem transport_tendsto {u : H1} (v : SmoothField) {a : ℕ → SmoothField}
    (ha : Tendsto (fun n => smooth (a n)) atTop (𝓝 u)) :
    Tendsto (fun n => transport (physical (a n)) (test v)) atTop (𝓝 (transport u.val (test v))) := by
  have h := ((WeakLimit.continuous_transport _ (MomentumPressure.smooth_physical v)).tendsto
    u.val).comp ((continuous_val.tendsto u).comp ha)
  simpa only [Function.comp_def,smooth_val] using h

theorem stress_bound (u : H1) (hu : u ∈ V1) (v : SmoothField) :
    |transport u.val (test v)| ≤ factor * ‖u‖^2 * ‖smooth v‖ := by
  obtain ⟨a,ha,hl⟩ := dense u hu
  exact le_of_tendsto_of_tendsto (transport_tendsto v hl).abs
    ((tendsto_const_nhds.mul (hl.norm.pow 2)).mul tendsto_const_nhds)
    (.of_forall fun n => stress_bound_smooth (a n) v (ha n))

theorem transport_sub (u : H1) (hu : u ∈ V1) (v w : SmoothField) :
    transport u.val (test (v-w)) = transport u.val (test v) - transport u.val (test w) := by
  obtain ⟨a,ha,hl⟩ := dense u hu
  exact tendsto_nhds_unique (transport_tendsto (v-w) hl)
    (((transport_tendsto v hl).sub (transport_tendsto w hl)).congr'
      (.of_forall fun n => (sub_smooth (a n) v w (ha n)).symm))

end SingleControl.WeakTorus
