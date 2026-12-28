module
public import SingleControl.HigherTorusGain

/-! Energy estimates for all smooth solutions, including nonzero means. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields smoothStates)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open CoreTransportSobolev (projectedMixed)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open Planar.Linearised
open scoped Topology ContDiff InnerProductSpace Interval
attribute [local irreducible] TorusSobolev.HasOrder
variable {F : Family} {Y Z W : ℝ → SmoothField} {v : SmoothField}
  {S a b t : ℝ} {M : ℝ → ℝ}
local notation "I" => Time S


def factor (M : ℝ → ℝ) (t s : I) :=
  Real.exp (∫ r in min (s:ℝ) t..max (s:ℝ) t, M r)

theorem uniform_factor (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (t s : I) :
    factor M t s ≤ Real.exp (∫ r in 0..S, M r) := by
  apply Real.exp_le_exp.mpr
  exact intervalIntegral.integral_mono_interval (le_min s.property.1 t.property.1)
    (min_le_max) (max_le s.property.2 t.property.2) (Eventually.of_forall hn)
    (hM.intervalIntegrable _ _)

theorem smooth_bound (hy : ∀ t ∈ Icc 0 S, Y t ∈ solenoidalFields)
    (hM : Continuous M) (hm : Majorant Y S M)
    (hw : Linearized Y 0 S W) (t s : I) :
    ‖realize 0 (W t)‖ ≤ factor M t s * ‖realize 0 (W s)‖ := by
  have hs : Icc (min (s:ℝ) t) (max (s:ℝ) t) ⊆ Icc 0 S :=
    Icc_subset_Icc (le_min s.property.1 t.property.1) (max_le s.property.2 t.property.2)
  have he := square_bound (f := fun r => ‖(realize 0 (W r)).val‖^2)
    (d := kineticRate Y W) (min_le_max (a := (s:ℝ)) (b := (t:ℝ))) hM
    (fun r hr => rate_derivative hw (hs hr)) (fun r hr => rate_bound hy hm hw (hs hr))
  rw [UniformPeriodic.zero_norm,UniformPeriodic.zero_norm,factor,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ) = 2 by norm_num]
  rcases le_total (s:ℝ) (t:ℝ) with h|h
  · simpa only [min_eq_left h,max_eq_right h] using he.1
  · simpa only [min_eq_right h,max_eq_left h] using he.2

theorem linear_smul (hw : Linearized Y 0 S W) (c : ℝ) :
    Linearized Y 0 S (fun t => c • W t) := by
  refine ⟨fun t ht => solenoidalFields.smul_mem _ (hw.sol t ht),?_⟩
  intro m t ht
  have he : projectedMixed m (Y t) (c • W t : SmoothField) (smooth _) (smooth _)
      (periodic _) (periodic _) =
      c • projectedMixed m (Y t) (W t) (smooth _) (smooth _) (periodic _) (periodic _) :=
    CoreTransportSobolev.projectedMixed_smul_right m _ _ (smooth _) (smooth _)
      (periodic _) (periodic _) c
  simp only [map_smul,he]
  simpa only [smul_neg,Pi.smul_def] using (hw.deriv m t ht).const_smul c

theorem linear_add (hw : Linearized Y 0 S W) (hz : Linearized Y 0 S Z) :
    Linearized Y 0 S (fun t => W t + Z t) := by
  simpa only [sub_self,zero_sub,sub_neg_eq_add] using hw.sub ((hz.sub hz).sub hz)

end SingleControl.HigherTorus
