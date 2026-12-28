module
public import SingleControl.WeakTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Energy-class Ladyzhenskaya control in the weak test norm -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicBalance
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations
open RealSmoothSobolev (SmoothField realize periodic)
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open SingleControl.WeakTorus
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

open PhysicalLadyzhenskaya LadyzhenskayaEnergyComparison

private theorem low (u : SmoothField) :
    ‖(realize 0 u).val‖ ≤ ‖physical u‖ := by
  have hp : 1 ≤ period := by unfold period; linarith [Real.pi_gt_three]
  have hz : physical (0 : SmoothField) = 0 := by rw [← smooth_val,map_zero]; rfl
  have hh := norm_physical u 0
  rw [hz,map_zero,show (0 : TorusSobolev.Sobolev ((0 : ℕ) : ℝ)).val = 0 from rfl,
    sub_zero,sub_zero] at hh
  rw [hh]
  exact le_mul_of_one_le_left (norm_nonneg _) hp

theorem base_norm (u : H1) : ‖u.val‖ ≤ ‖u‖ :=
  PeriodRealSobolev.underlying_norm_le period_pos (Nat.cast_nonneg 1) u

private theorem sharper {t c a b x w z y : ℝ}
    (ht : t^2 ≤ 8*c*a*x^2*(x^2+b))
    (hc : 0 ≤ c) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : a ≤ y^2) (h₂ : b ≤ z^2) (h₃ : x ≤ w) (h₄ : w ≤ z) :
    |t| ≤ Real.sqrt (16*c)*w*z*y := by
  have hw := hx.trans h₃
  have hz := hw.trans h₄
  have he := pow_le_pow_left₀ hx h₃ 2
  have he' := pow_le_pow_left₀ hx (h₃.trans h₄) 2
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = t ^ 2 := sq_abs t
    _ ≤ _ := ht
    _ ≤ 8*c*y^2*w^2*(z^2+z^2) := by gcongr
    _ = _ := by rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring

theorem test_bound (u v : SmoothField) (hu : u ∈ solenoidalFields) :
    |transport (physical u) (test v)| ≤ factor * ‖physical u‖ * ‖smooth u‖ * ‖smooth v‖ := by
  have he := base_norm (smooth u)
  rw [smooth_val] at he
  have hb := sharper (background_pairing_sq v u) constant_nonneg
    (gradientEnergy_nonneg v) (gradientEnergy_nonneg u) (norm_nonneg _) (norm_nonneg _)
    (gradient_bound v) (gradient_bound u) (low u) he
  rw [stress_identity _ _ hu,abs_mul,abs_of_nonneg (sq_nonneg period)]
  unfold factor
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (sq_nonneg period)

theorem test_bound_state (z : V1) (v : SmoothField) :
    |transport z.val.val (test v)| ≤ factor * ‖z.val.val‖ * ‖z.val‖ * ‖smooth v‖ := by
  obtain ⟨a,ha,hl⟩ := dense z.val z.property
  have he : Tendsto (fun n => physical (a n)) atTop (𝓝 z.val.val) := by
    exact ((continuous_val.tendsto z.val).comp hl).congr' (.of_forall fun n => smooth_val (a n))
  exact le_of_tendsto_of_tendsto (transport_tendsto v hl).abs
    (((tendsto_const_nhds.mul he.norm).mul hl.norm).mul tendsto_const_nhds)
    (.of_forall fun n => test_bound (a n) v (ha n))

def nonlinear (z : V1) := factor * ‖z.val.val‖ * ‖z.val‖

theorem stress_estimate (z v : V1) : |stress z v| ≤ nonlinear z * ‖v.val‖ := by
  obtain ⟨a,_,ha⟩ := dense v.val v.property
  exact le_of_tendsto_of_tendsto (stress_limit z v a ha).abs
    (tendsto_const_nhds.mul ha.norm) (.of_forall fun n => test_bound_state z (a n))

theorem stress_increment (z v w : V1) :
    |stress z v - stress z w| ≤ nonlinear z * dist v w := by
  obtain ⟨a,_,ha⟩ := dense v.val v.property
  obtain ⟨b,_,hb⟩ := dense w.val w.property
  apply le_of_tendsto_of_tendsto ((stress_limit z v a ha).sub (stress_limit z w b hb)).abs
    ((ha.dist hb).const_mul (nonlinear z))
  filter_upwards with n
  have he := test_bound_state z (a n - b n)
  rw [transport_sub _ z.property,map_sub,← dist_eq_norm] at he
  exact he

end SingleControl.PeriodicBalance
