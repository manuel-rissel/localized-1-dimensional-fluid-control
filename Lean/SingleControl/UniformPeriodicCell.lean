module
public import SingleControl.UniformPeriodicCharge
public import SingleControl.UniformPeriodicCorrection
public import FlowAnalysis.PhysicalPressureRecovery

/-! # One free cell followed by its integrated frozen-force jump -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T R B M t d a b c l L : ℝ} {x y z : X} {F G : ℝ → L2}
open PhysicalEnergyEvolution (norm_sq_hasDerivAt abs_real_inner_le_norm)
open PhysicalControlReachability (rhs)
open PhysicalForcedReference (Reference field)
open PhysicalTrajectoryUniqueness (derivativeBound_le_H3)
open EnergyApproximation (velocity memLp_family)
variable {δ H : ℝ} {p q w : SmoothField} {Y Z : ℝ → SmoothField}
variable {hl : 0 < l} {hle : l ≤ L} {hT : 0 < T} {s r : ℝ}
  {K : Set X} {ε η : ℝ}

open PhysicalPressureRecovery (projectedField realize_projectedField)
open TorusSobolev (projection)

theorem pressure_projection (w : SmoothField) :
    projection ((0:ℕ):ℝ) (realize 0 w) ∈ phase 0 := by
  have h : projectedField w ∈ solenoidalFields := by
    apply (PhysicalPhaseSpace.projection_realize_iff 0 _).mp
    rw [realize_projectedField,TorusSobolev.projection_idempotent]
  rw [← realize_projectedField]
  exact (state _ h).property

def read : SmoothField →ₗ[ℝ] X :=
  (((projection ((0:ℕ):ℝ)).restrictScalars ℝ).toLinearMap.comp (realize 0)).codRestrict
    (phase 0) pressure_projection

theorem read_state (hw : w ∈ solenoidalFields) : read w = state w hw :=
  Subtype.ext (PhysicalPhaseSpace.projection_realize _ _ hw)

theorem read_val (hw : w ∈ solenoidalFields) : (read w).val = realize 0 w :=
  PhysicalPhaseSpace.projection_realize _ _ hw

theorem idle_compare (hl : 0 < l) (q : Parameters l L R T)
    (hst : Window T s t) (hH : 0 ≤ H) (hδ : 0 < δ)
    (h : Track (q.ν/period^2) (t-s) H B Y (fun _ => 0)) (x : X) :
    dist (idle hl s t q x) (read (Y (t-s))) ^ 2 ≤
      Real.exp (rate H δ * (t-s)) *
        (dist x (read (Y 0))^2 + charge δ B s t q) := by
  have hd := sub_pos.mpr hst.2.1
  obtain ⟨u,hu,he⟩ := idle_end hl hst q x
  have hw := estimate (hl.trans_le q.band.1) hd hH hδ h (q.input.shift hst) hu he
  have hzero : (fun _ : ℝ => physical 0) = 0 := by
    funext r
    rw [← realization_realize 0,map_zero,map_zero]
    rfl
  rw [hzero,sub_zero] at hw
  rw [read_state (h.sol _ (right_mem_Icc.mpr hd.le)),read_state (h.sol _ (left_mem_Icc.mpr hd.le)),
    charge_cost _ _ hst.2.1.le]
  exact hw

theorem cell (hl : 0 < l) (q : Parameters l L R T)
    (hst : Window T s t) (hH : 0 ≤ H) (hδ : 0 < δ)
    (h : Track (q.ν/period^2) (t-s) (H+1) (B+1)
      (corrected Y (Z (s-a)) (s-a)) (fun _ => 0)) (x : X) :
    dist (idle hl s t q x + (t-s) • read (Z (s-a))) (read (Y (t-a))) ^ 2 ≤
      Real.exp (rate (H+1) δ * (t-s)) *
        (dist x (read (Y (s-a)))^2 + charge δ (B+1) s t q) := by
  have he := idle_compare hl q hst (add_nonneg hH zero_le_one) hδ h x
  simp only [corrected,show s-a+(t-s) = t-a by ring,add_zero,zero_smul,sub_zero,
    map_sub,map_smul] at he
  rw [dist_eq_norm,sub_sub_eq_add_sub] at he
  rwa [dist_eq_norm]

end SingleControl.UniformPeriodic
