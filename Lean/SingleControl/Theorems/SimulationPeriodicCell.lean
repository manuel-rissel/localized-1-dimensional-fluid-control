module
public import SingleControl.Theorems.SimulationPeriodicEnergy

/-! # One exact integral impulse and a possible pre-existing jump -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation.Periodic
open Set MeasureTheory Auxiliary Auxiliary.Torus
open FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields projection_realize)
open PhysicalControlReachability (rhs)
open PhysicalObservations (physical physical_add physical_sub realization realization_realize)
open PhysicalEnergy (unitCell)
open TorusSobolev (projection)
open UniformPeriodic (X read read_val read_state view view_state dist_view idle idle_end Parameters)
open UniformReturn (space Window)
open Planar.Interior.SmoothReturn (Through)
open ForceProjection (project)
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
local instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp isCompact_Icc

variable {u D : ℝ → SmoothField} {s t v ν T l L R W M δ : ℝ}

def rate (L W M δ : ℝ) := residualRate physicalFactor (L/period^2) W M δ

theorem cell (hl : 0 < l) (q : Parameters l L R T) (hw : Window T s t)
    (hu : Joint u) (hd : Joint D) (hδ : t-s ≤ δ) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hs : ∀ v ∈ Icc s t, u v ∈ solenoidalFields)
    (hD : ∀ v ∈ Icc s t, D v ∈ solenoidalFields)
    (hb : ∀ x ∈ unitCell, ∀ v ∈ Icc s t, Through 1 (u v).val x W)
    (hc : ∀ x ∈ unitCell, ∀ v ∈ Icc s t, Through 2 (D v).val x M)
    (x Z : X) :
    Estimate (cost (magnitude unitCell hu) (gradientRate M δ) s t)
      (cost (fun v => ordinaryL2Norm (residual q hu D v)) (rate L W M δ) s t)
      (period^2 * dist x (read (u s)))
      (period^2 * dist (idle hl s t q x + ((∫ v in s..t, read (D v)) + Z))
        (read (u t) + Z)) := by
  have hst := hw.2.1.le
  have he := free hl q hw x (jointly hu hd s) (fun v hv =>
    solenoidalFields.sub_mem (hs _ hv)
      (impulse_solenoidal hd hv.1 (fun z hz => hD z ⟨hz.1,hz.2.trans hv.2⟩)))
  have h₀ : read (corrected u hd s s) = read (u s) := by
    rw [corrected,map_sub,exact_integral hd le_rfl,intervalIntegral.integral_same,sub_zero]
  have h₁ : read (corrected u hd s t) = read (u t) - ∫ v in s..t, read (D v) := by
    rw [corrected,map_sub,exact_integral hd hst]
  rw [h₀,h₁] at he
  have hz (a b c Z : X) : dist (a + (b + Z)) (c + Z) = dist a (c-b) := by
    rw [← add_assoc,dist_add_right,dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub]
  rw [hz]
  have hν : |q.ν| ≤ L := by rw [abs_of_pos (hl.trans_le q.band.1)]; exact q.band.2
  have hcost := cell_costs hu hd hst hδ hν hM hW hb hc
  exact accumulate he (mul_nonneg (sq_nonneg _) dist_nonneg) hcost
    (enlarge_residual hst period_pos.le (residual_integrable q hu hd hw)
      (project.continuous.comp (physical_continuous (change_jointly hu hd s (q.ν/period^2))))
      (residual_identity q hu hd s))

end SingleControl.Theorems.Simulation.Periodic
