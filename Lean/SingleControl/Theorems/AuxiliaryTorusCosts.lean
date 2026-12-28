module

public import SingleControl.Theorems.AuxiliaryTorusPhysical

/-! # Both integrated error bounds in the physical torus normalization -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary.Torus
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField)
open PhysicalObservations (physical)
open PhysicalEnergy (unitCell)
open UniformPeriodic (read)
open Planar.Interior.SmoothReturn (Through)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp isCompact_Icc

variable {D u : ℝ → SmoothField} {s t ν M W V δ : ℝ}

def physicalFactor : ℝ := period^2 * factor

theorem ordinary_bound (w : SmoothField) :
    ordinaryL2Norm (ForceProjection.project (physical w)) ≤ physicalFactor * ‖restrictCell w‖ := by
  rw [ordinary_projected,physicalFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (read_bound _) (sq_nonneg _)

theorem ordinary_continuous (hd : Joint D) :
    Continuous (fun r => ordinaryL2Norm (ForceProjection.project (physical (D r)))) := by
  simp_rw [ordinary_projected]
  exact continuous_const.mul (read_joint hd).norm

theorem cell_costs (hu : Joint u) (hd : Joint D) (hst : s ≤ t) (hδ : t-s ≤ δ)
    (hν : |ν| ≤ V) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hw : ∀ x ∈ unitCell, ∀ r ∈ Icc s t, Through 1 (u r).val x W)
    (hb : ∀ x ∈ unitCell, ∀ r ∈ Icc s t, Through 2 (D r).val x M) :
    Costs (residualRate physicalFactor (V/period^2) W M δ) (gradientRate M δ) s t
      (∫ r in s..t, ordinaryL2Norm (ForceProjection.project
        (physical (change (ν/period^2) (u r) (impulse hd s r)))))
      ((∫ r in s..t, ‖gradient unitCell (slice (corrected_joint hu hd s) r)‖) -
        ∫ r in s..t, ‖gradient unitCell (slice hu r)‖) := by
  refine Costs.cell ?_ (gradient_integral hu hd hst hδ hM hb)
  have hc := ordinary_continuous (change_jointly hu hd s (ν/period^2))
  rw [mul_comm _ (t-s),← smul_eq_mul,← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hst (hc.intervalIntegrable s t)
    (continuous_const.intervalIntegrable s t) (fun r hr => ?_)
  have hv := (abs_nonneg _).trans hν
  have hp : 0 ≤ physicalFactor := mul_nonneg (sq_nonneg _) factor_nonneg
  have hd' := (sub_nonneg.mpr hst).trans hδ
  have hν' : |ν/period^2| ≤ V/period^2 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg period)]
    exact div_le_div_of_nonneg_right hν (sq_nonneg _)
  refine (ordinary_bound _).trans (mul_le_mul_of_nonneg_left ?_ hp)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  exact cell_bound hd hν' hM hw hb hδ r hr x x.property

end SingleControl.Theorems.Auxiliary.Torus
