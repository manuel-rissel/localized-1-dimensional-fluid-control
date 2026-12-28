module

public import SingleControl.Theorems.AuxiliaryTorus
public import SingleControl.UniformPeriodicGenerated
public import ControlFoundations.ForceProjection
public import FlowAnalysis.PhysicalTranslatedControl

/-! # The physical torus, including its constant component -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary.Torus
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open PhysicalObservations (physical realization realization_realize)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalEnergy (unitCell)
open PhysicalMean (physicalMean)
open PhysicalTranslatedControl (laplacianField transportField)
open UniformPeriodic (X read read_val read_state view norm_view view_state physical_pullback)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompleteSpace X := ForcedEvolution.phase_complete 0

variable {D u : ℝ → SmoothField} {s t : ℝ}

theorem impulse_mean (hd : Joint D) (hst : s ≤ t)
    (hs : ∀ r ∈ Icc s t, physicalMean (D r) = 0) :
    physicalMean (impulse hd s t) = 0 := by
  have hi : Integrable (fun p : (ℝ × ℝ) × ℝ => (D p.2).val p.1)
      ((volume.restrict unitCell).prod (volume.restrict (Icc s t))) := by
    rw [Measure.prod_restrict]
    exact (swap_smooth hd).continuous.continuousOn.integrableOn_compact
      (IsCompact.prod isCompact_Icc isCompact_Icc)
  change (∫ x in unitCell, primitive (fun r => (D r).val) s t x) = 0
  rw [primitive_eq _ hst,integral_integral_swap (f := fun x r => (D r).val x) hi]
  exact (setIntegral_congr_fun measurableSet_Icc hs).trans (by simp)

theorem physical_projection (w : SmoothField) :
    ForceProjection.project (physical w) = view (read w) := by
  apply (PeriodL2.pullback period_pos).injective
  change _ = PeriodL2.pullback period_pos
    (realization 0 (TorusSobolev.projection ((0:ℕ):ℝ) (realize 0 w)))
  rw [ForceProjection.pullback_project, ← realization_realize 0,physical_pullback,
    physical_pullback,TorusSobolev.projection_underlying,TorusFourier.leray.map_smul_of_tower]

theorem ordinary_projected (w : SmoothField) :
    ordinaryL2Norm (ForceProjection.project (physical w)) = period^2 * ‖read w‖ := by
  rw [physical_projection,ordinaryL2Norm,norm_view,← mul_assoc,← sq]

theorem physical_integral (hd : Joint D) (hst : s ≤ t)
    (hs : ∀ r ∈ Icc s t, D r ∈ solenoidalFields) :
    view (∫ r in s..t, read (D r)) = physical (impulse hd s t) ∧
      physical (impulse hd s t) = ∫ r in s..t, physical (D r) := by
  have e : view (∫ r in s..t, read (D r)) = physical (impulse hd s t) := by
    rw [← exact_integral hd hst,read_state (impulse_solenoidal hd hst hs),
      view_state (impulse_solenoidal hd hst hs)]
  refine ⟨e,?_⟩
  rw [← e,← view.intervalIntegral_comp_comm ((read_joint hd).intervalIntegrable s t)]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hst] at hr
  rw [read_state (hs r hr),view_state (hs r hr)]

def change (ν : ℝ) (w J : SmoothField) : SmoothField :=
  ν • laplacianField J + transportField w J + transportField J w - transportField J J

theorem change_value (ν : ℝ) (w J : SmoothField) :
    (change ν w J).val = changeField ν w.val J.val := rfl

theorem change_jointly (hu : Joint u) (hd : Joint D) (s ν : ℝ) :
    Joint (fun r => change ν (u r) (impulse hd s r)) :=
  change_joint hu (primitive_joint hd s) ν

end SingleControl.Theorems.Auxiliary.Torus
