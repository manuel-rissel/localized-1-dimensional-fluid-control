module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedMean
public import FlowAnalysis.ConstructedStandardEvolution

/-!
# Evolution before the final control interval

We allow an arbitrary smooth space-time force after a positive free
regularization interval. Its spatial average and divergence are unrestricted.
The positive-time smooth solution is constructed on the unit cell, joined
to the rough free evolution and rescaled to the physical period. The weak
solution includes the energy identity across the joining time.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedPrefix

open Set MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev TorusSobolev PhysicalControlReachability
open PhysicalControlWords PhysicalForcedReference MainTheoremInterfaces
open CanonicalLinearizedProjection (Family)

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν τ T S : ℝ}

/-- The force extension outside the solution interval is used only
for the global boundedness requirement in the trajectory definition. -/
theorem exists_smooth (D : SmoothForcedEvolution.Data ν) (hS : 0 ≤ S)
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : Registry.Plane → Registry.Plane) p = 0)
    (F : Family) :
    ∃ y : Sobolev 0, ∃ w : RealOrderPhysicalTrajectories.Trajectory 0 ν ⊤ S
      (RealOrderPhysicalTrajectories.realizeReal 0 v) y,
      ∀ t ∈ Icc 0 S, w.force t = field F t := by
  let a : Arc 0 ν ⊤ S (realize 0 v) (realize 0 (D.curve v F S)) :=
    { duration_nonneg := hS
      state := D.curve v F
      force := field F
      state_continuous := fun t ht =>
        (D.hasDerivAt v hv F 0 t ht.1).continuousAt.continuousWithinAt
      force_continuous := (field_contDiff F 0).continuous.continuousOn
      state_divergence := fun t ht => D.divergence v hv F t ht.1
      force_mem := fun _ _ => Submodule.mem_top
      equation := fun t ht => D.hasDerivAt v hv F 0 t ht.1.le
      initial := by rw [D.initial]
      terminal := rfl }
  let w := RealOrderPhysicalTrajectories.ofNat (r := 0) le_rfl (by norm_num) (ofArc a)
  rw [← RealOrderPhysicalTrajectories.lower_realize 0 0 (by norm_num) v]
  refine ⟨_,w,?_⟩
  intro t ht
  change field F (clamp S t) = field F t
  rw [clamp_eq ht]

/-- The free interval and the forced interval form one trajectory, with
the incoming smooth state fixed by the genuine regularizing evolution. -/
theorem exists_unit (D : StandardEvolution ν) (hτ : 0 < τ) (hT : τ < T)
    (x : PhysicalEndpointExtension.Phase ((0 : ℕ) : ℝ)) (F : Family) :
    ∃ y : Sobolev 0, ∃ w : RoughPhysicalTrajectories.Trajectory 0 ν ⊤ T x.val y,
      ∀ t ∈ Icc 0 T, w.force t = if t ≤ τ then 0 else field F (t-τ) := by
  let R := D.regularizingFree x
  obtain ⟨y,w,hf⟩ := exists_smooth D.smoothForce (sub_nonneg.mpr hT.le)
    (R.smoothState τ) (R.divergence τ hτ) F
  have h : τ + (T-τ) = T := add_sub_cancel _ _
  suffices ∃ y : Sobolev 0, ∃ w : RoughPhysicalTrajectories.Trajectory 0 ν ⊤ (τ+(T-τ)) x.val y,
      ∀ t ∈ Icc 0 T, w.force t = if t ≤ τ then 0 else field F (t-τ) by
    rwa [h] at this
  refine ⟨y,RoughPhysicalTrajectories.prepend R hτ w,?_⟩
  intro t ht
  rw [RoughPhysicalTrajectories.prepend_force,join]
  split
  · rfl
  · exact hf (t-τ) ⟨sub_nonneg.mpr (le_of_not_ge ‹¬t ≤ τ›),sub_le_sub_right ht.2 τ⟩

theorem physical_zero : physical 0 = 0 := by
  rw [← realization_realize 0, map_zero, map_zero]

/-- Weak solution with the exact prescribed force on the entire prefix.
No compatibility condition is imposed on the end of this interval. -/
theorem exists_solution (hν : 0 < ν) (hτ : 0 < τ) (hT : τ < T)
    {u₀ : L2} (hu : Velocity u₀) (F : Family) :
    ∃ u, Solution ν T u₀ (fun t => if t ≤ τ then 0 else physical (field F (t-τ))) u := by
  let D := ConstructedStandardEvolution.standardEvolution (ν / period ^ 2)
    (div_pos hν (sq_pos_of_pos period_pos))
  let x := normalizedInitial period_pos u₀ hu.1 (weaklySolenoidal_period hu.2)
  obtain ⟨y,w,hw⟩ := exists_unit D hτ hT x F
  let W := PeriodRoughTrajectories.trajectoryRescale period_pos (ν := ν) w
  have h₀ : (PeriodRealSobolev.rescale period_pos ((0 : ℕ) : ℝ) x.val).val = u₀ := by
    rw [show x.val = PeriodRealSobolev.normalize period_pos ((0 : ℕ) : ℝ)
      (initialL2 period_pos u₀) from rfl,PeriodRealSobolev.rescale_normalize]
    rfl
  have hsol := WeakTest.solution W hν
  rw [h₀] at hsol
  refine ⟨EnergyClass.state W,ForceProjection.solution_congr ?_ hsol⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ForceProjection.project (physical (w.force t)) = _
  rw [hw t ht]
  by_cases he : t ≤ τ
  · rw [ite_eq_left he,ite_eq_left he,physical_zero]
  · rw [ite_eq_right he,ite_eq_right he]

end ControlFoundations.ForcedPrefix
