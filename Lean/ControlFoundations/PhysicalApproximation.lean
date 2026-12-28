module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PhysicalObservations

/-!
# Smooth approximation with the exact L² observations

The target need only have finite energy. Choose a reference velocity with
its mean, and approximate the difference by smooth variations. Solving the
finite-dimensional correction problem on the image of these variations
preserves the mean even when the observations include constant fields.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PhysicalObservations

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open RealOrderPhysicalTrajectories PeriodRoughControlFamilies
open scoped ComplexConjugate

abbrev Plane := ℝ × ℝ

attribute [local irreducible] TorusSobolev.HasOrder

/-- Compatibility of the distributional tests in the independent statement
with the derivative of a smooth scalar on the periodic quotient. -/
theorem weaklySolenoidal_period {u : L2} (hu : IsWeaklySolenoidal u) :
    PeriodWeakDivergence.IsWeaklySolenoidal period_pos u := by
  intro φ
  have hd (i : Fin 2) (q : Torus) :
      PeriodWeakDivergence.derivative period_pos φ i q =
      fderiv ℝ (fun x : Plane => φ.val (toTorus x)) (representative q) (direction i) := by
    have h := PeriodWeakDivergence.derivative_toTorus period_pos φ i (representative q)
    change PeriodWeakDivergence.derivative period_pos φ i (toTorus (representative q)) =
      fderiv ℝ (fun x : Plane => φ.val (toTorus x)) (representative q) (direction i) at h
    have he : toTorus (representative q) = q := by
      funext j
      fin_cases j <;> exact Quotient.out_eq _
    simpa only [he] using h
  change (∑ i : Fin 2, ∫ q, conj (PeriodWeakDivergence.derivative period_pos φ i q) *
    u i q ∂haar) = 0
  simpa only [hd] using hu φ.val φ.property

def unitState (u : L2) : Sobolev 0 :=
  PeriodRealSobolev.normalize period_pos 0 (PeriodRealSobolev.ofL2 period_pos u)

theorem unitState_physical (v : SmoothField) :
    unitState (physical v) = realizeReal 0 v := by
  have he : PeriodRealSobolev.ofL2 period_pos (physical v) =
      PeriodRealSobolev.realize period_pos 0 (PeriodGeometry.rescale period_pos v) := by
    apply Subtype.ext
    rw [PeriodRealSobolev.realize_underlying]
    rfl
  rw [unitState, he, PeriodRealSobolev.realize_rescale, PeriodRealSobolev.normalize_rescale]

theorem unitState_mean (u : L2) (i : Fin 2) :
    TorusFourier.mean (unitState u).val i = period⁻¹ • mean u i := by
  rw [unitState, mean_normalize]
  rfl

theorem same_mean_iff (u v : L2) : mean u = mean v ↔
    TorusFourier.mean (unitState u).val = TorusFourier.mean (unitState v).val := by
  constructor
  · intro h
    ext1 i
    rw [unitState_mean,unitState_mean,h]
  · intro h
    funext i
    have he := congrArg (fun p : FourierLeray.Coefficient => p i) h
    change TorusFourier.mean (unitState u).val i = TorusFourier.mean (unitState v).val i at he
    rw [unitState_mean,unitState_mean] at he
    exact smul_right_injective ℂ (inv_ne_zero period_pos.ne') he

theorem realization_zero (u : L2) :
    (PeriodRealSobolev.rescale period_pos 0 (unitState u)).val = u := by
  rw [unitState, PeriodRealSobolev.rescale_normalize]
  rfl

theorem norm_sub_unitState (u v : L2) :
    ‖u-v‖ = period * ‖unitState u - unitState v‖ := by
  rw [← PeriodRealSobolev.norm_rescale period_pos 0, map_sub,
    PeriodRealSobolev.norm_zero]
  change ‖u-v‖ = ‖(PeriodRealSobolev.rescale period_pos 0 (unitState u)).val -
    (PeriodRealSobolev.rescale period_pos 0 (unitState v)).val‖
  rw [realization_zero,realization_zero]
  rfl

theorem exists_same_mean (u : L2) (hu : Velocity u) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : SmoothField, v ∈ solenoidalFields ∧ mean u = mean (physical v) ∧
      ‖u - physical v‖ < ε := by
  have hr : TorusReal.IsReal (unitState u).val :=
    normalize_isReal period_pos 0 (PeriodRealSobolev.ofL2 period_pos u) hu.1
  have hd : TorusWeakDivergence.IsWeaklySolenoidal (unitState u).val :=
    normalize_isWeaklySolenoidal period_pos 0 (PeriodRealSobolev.ofL2 period_pos u)
      (weaklySolenoidal_period hu.2)
  obtain ⟨v,hv,hm,he⟩ := RealOrderTargetDensity.exists_smooth_approximation 0
    (unitState u) hr hd (ε / period) (div_pos hε period_pos)
  refine ⟨v,hv,?_,?_⟩
  · rw [same_mean_iff,unitState_physical]
    exact hm.symm
  · rw [norm_sub_unitState,unitState_physical,mul_comm]
    exact (lt_div_iff₀ period_pos).mp he

theorem regular_difference (v w : SmoothField) (hv : v ∈ solenoidalFields)
    (hw : w ∈ solenoidalFields) (hm : mean (physical v) = mean (physical w)) :
    physical v - physical w ∈ regular := by
  rw [same_mean_iff,unitState_physical,unitState_physical] at hm
  have h : PhysicalMean.physicalMean v = PhysicalMean.physicalMean w := by
    apply PhysicalControlMomentum.physicalMean_eq_of_momentum_eq 0
    simpa only [PhysicalControlMomentum.momentum_apply,realizeReal_underlying,
      PhysicalSobolevLowering.realize_underlying] using hm
  apply (mem_regular_iff _).mpr
  refine ⟨v-w,solenoidalFields.sub_mem hv hw,?_,physical_sub v w⟩
  exact (PhysicalMean.physicalMean_sub v w (smooth v).continuous (smooth w).continuous).trans
    (sub_eq_zero.mpr h)

/-- Every compatible target belongs to the affine space of variations
through a smooth solenoidal reference. -/
theorem target_sub_mem {u : L2} (hu : Velocity u) (v : SmoothField)
    (hv : v ∈ solenoidalFields) (hm : mean u = mean (physical v)) :
    u - physical v ∈ variations := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,hmean,he⟩ := exists_same_mean u hu ε hε
  refine ⟨physical w - physical v, regular_difference w v hw hv (hmean.symm.trans hm), ?_⟩
  rwa [dist_sub_right,dist_eq_norm]

end ControlFoundations.PhysicalObservations
