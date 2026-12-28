module
public import SingleControl.WeakTorusBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Stress on energy-class fields by continuous extension -/

@[expose] public noncomputable section
namespace SingleControl.WeakTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations RealSmoothSobolev
open PhysicalForcedReference EnergyApproximation PhysicalPhaseSpace
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

theorem stress_distance (u : V1) (v w : SmoothField) :
    dist (transport u.val.val (test v)) (transport u.val.val (test w)) ≤
      factor * ‖u.val‖^2 * dist (smooth v) (smooth w) := by
  have h := stress_bound u.val u.property (v-w)
  rw [transport_sub _ u.property,map_sub] at h
  rwa [Real.dist_eq, dist_eq_norm]

theorem exists_stress (u v : V1) :
    ∃ t : ℝ, ∀ a : ℕ → SmoothField,
      Tendsto (fun n => smooth (a n)) atTop (𝓝 v.val) →
      Tendsto (fun n => transport u.val.val (test (a n))) atTop (𝓝 t) := by
  obtain ⟨b,_,hb⟩ := dense v.val v.property
  let c := factor * ‖u.val‖^2
  have hc : CauchySeq (fun n => transport u.val.val (test (b n))) := by
    have hd := cauchySeq_iff_tendsto_dist_atTop_0.mp hb.cauchySeq
    have hm := hd.const_mul c
    rw [mul_zero] at hm
    exact cauchySeq_iff_tendsto_dist_atTop_0.mpr (squeeze_zero'
      (.of_forall fun _ => dist_nonneg) (.of_forall fun n => stress_distance u (b n.1) (b n.2)) hm)
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨t,fun a ha => tendsto_of_tendsto_of_dist ht ?_⟩
  have hm := (hb.dist ha).const_mul c
  rw [dist_self,mul_zero] at hm
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun n => stress_distance u (b n) (a n)) hm

/-- The integral of the physical quadratic stress against the weak derivative
of a solenoidal H¹ test, defined by the unique continuous extension. -/
def stress (u v : V1) : ℝ := (exists_stress u v).choose

theorem stress_limit (u v : V1) (a : ℕ → SmoothField)
    (ha : Tendsto (fun n => smooth (a n)) atTop (𝓝 v.val)) :
    Tendsto (fun n => transport u.val.val (test (a n))) atTop (𝓝 (stress u v)) :=
  (exists_stress u v).choose_spec a ha

theorem stress_eq (u v : V1) (a : SmoothField) (ha : smooth a = v.val) :
    stress u v = transport u.val.val (test a) :=
  tendsto_nhds_unique (stress_limit u v (fun _ => a) (by rw [← ha]; exact tendsto_const_nhds))
    tendsto_const_nhds

theorem stress_abs (u v : V1) : |stress u v| ≤ factor * ‖u.val‖^2 * ‖v.val‖ := by
  obtain ⟨a,_,ha⟩ := dense v.val v.property
  exact le_of_tendsto_of_tendsto (stress_limit u v a ha).abs
    (tendsto_const_nhds.mul ha.norm)
    (.of_forall fun n => stress_bound u.val u.property (a n))

theorem stress_continuous (u : V1) : Continuous (stress u) := by
  apply LipschitzWith.continuous (K := ⟨factor * ‖u.val‖^2,
    mul_nonneg factor_nonneg (sq_nonneg _)⟩)
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  obtain ⟨a,_,ha⟩ := dense v.val v.property
  obtain ⟨b,_,hb⟩ := dense w.val w.property
  exact le_of_tendsto_of_tendsto ((stress_limit u v a ha).dist (stress_limit u w b hb))
    ((ha.dist hb).const_mul _) (.of_forall fun n => stress_distance u (a n) (b n))

end SingleControl.WeakTorus
