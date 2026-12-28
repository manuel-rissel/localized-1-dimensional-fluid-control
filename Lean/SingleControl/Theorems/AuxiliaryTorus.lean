module

public import SingleControl.Theorems.AuxiliaryCosts
public import SingleControl.Theorems.AuxiliaryMesh
public import SingleControl.Theorems.AuxiliaryTrace
public import SingleControl.UniformPeriodicCell
public import SingleControl.AppendixEstimatesCell

/-! # Exact force primitives in the periodic energy space -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary.Torus
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalEnergy (unitCell)
open LocalizedBoundary.Spatial (vectorEquiv)
open AppendixEstimates.Periodic (sample sample_mem sample_norm)
open UniformPeriodic (X read read_val zero_norm)
open scoped ENNReal ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

local notation "μ" => volume.restrict unitCell
local instance : CompleteSpace X := ForcedEvolution.phase_complete 0
local instance : CompactSpace unitCell := isCompact_iff_compactSpace.mp isCompact_Icc

def restrictCell : SmoothField →ₗ[ℝ] C(unitCell,ℝ × ℝ) where
  toFun u := restriction unitCell (smooth u).continuous
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def factor : ℝ :=
  (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ‖vectorEquiv.toContinuousLinearMap‖

theorem factor_nonneg : 0 ≤ factor := by unfold factor; positivity

theorem chart_bound (u : SmoothField) : ‖realize 0 u‖ ≤ factor * ‖restrictCell u‖ := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (isCompact_Icc (a := ((0,0) : ℝ × ℝ)) (b := (1,1))).measure_lt_top.ne
  rw [zero_norm, ← sample_norm, factor,mul_assoc]
  refine Lp.norm_le_of_ae_bound
    (mul_nonneg (norm_nonneg vectorEquiv.toContinuousLinearMap) (norm_nonneg (restrictCell u))) ?_
  filter_upwards [MemLp.coeFn_toLp (sample_mem u),ae_restrict_mem
    (show MeasurableSet unitCell from measurableSet_Icc)] with x hx hx'
  change ‖((sample_mem u).toLp _) x‖ ≤ _
  rw [hx]
  exact (vectorEquiv.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((restrictCell u).norm_coe_le_norm ⟨x,hx'⟩) (norm_nonneg _))

theorem read_bound (u : SmoothField) : ‖read u‖ ≤ factor * ‖restrictCell u‖ :=
  (TorusSobolev.projection_norm_le ((0:ℕ):ℝ) (realize 0 u)).trans (chart_bound u)

variable {D : ℝ → SmoothField} {s t : ℝ}

abbrev Joint (D : ℝ → SmoothField) := Smooth (fun t => (D t).val)

def impulse (hd : Joint D) (s t : ℝ) : SmoothField :=
  ⟨primitive (fun r => (D r).val) s t, slice (primitive_joint hd s) t, by
    intro x n
    unfold primitive
    exact intervalIntegral.integral_congr fun r _ => periodic (D r) x n⟩

theorem impulse_solenoidal (hd : Joint D) (hst : s ≤ t)
    (hs : ∀ r ∈ Icc s t, D r ∈ solenoidalFields) :
    impulse hd s t ∈ solenoidalFields :=
  fun _ => divergence_zero hd hst fun r hr => hs r hr _

theorem read_joint (hd : Joint D) : Continuous (fun r => read (D r)) :=
  read_continuous restrictCell read read_bound (restriction_continuous unitCell hd)

theorem exact_integral (hd : Joint D) (hst : s ≤ t) :
    read (impulse hd s t) = ∫ r in s..t, read (D r) := by
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  exact read_integral restrictCell read read_bound (D := D) (J := impulse hd s t)
    (s := s) (t := t) (restriction_continuous unitCell hd)
    (restriction_integral (K := unitCell) hd hst)

theorem unprojected_integral (hd : Joint D) (hst : s ≤ t)
    (hs : ∀ r ∈ Icc s t, D r ∈ solenoidalFields) :
    (∫ r in s..t, read (D r)).val = realize 0 (impulse hd s t) := by
  rw [← exact_integral hd hst,read_val (impulse_solenoidal hd hst hs)]

end SingleControl.Theorems.Auxiliary.Torus
