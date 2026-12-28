module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalGlobalConnections

@[expose] public section

/-!
# Nine fixed physical actuators and independent control of the actual mean

Two coordinate multiples of one constructed normalized localized bump are
appended to the fixed seven profiles. The bump and all nine profiles
are fixed by the geometric scale before choosing endpoints, viscosity,
Sobolev order, time or accuracy. Their span has dimension at most nine
and is localized before applying any Leray projection.

The additional mean force has any prescribed actual physical mean. No
solenoidality of these two applied forces is asserted or needed: the
Navier--Stokes equation uses the full, mean-preserving Leray projection.
-/

noncomputable section

namespace FlowAnalysis.PhysicalNineActuators

open Set MeasureTheory RealSmoothSobolev PhysicalStress Periodization
open LocalTorusForcing TorusFourier PhysicalMean

abbrev Plane := ℝ × ℝ

def bump {a : ℝ} (ha : 0 < a) :
    NormalizedLocalizedBump.Data (PhysicalGlobalConnections.controlRegion a) :=
  (PhysicalGlobalConnections.geometry ha).bump

/-- A literal localized physical force with prescribed actual mean. -/
def meanForce {a : ℝ} (ha : 0 < a) (q : Plane) : SmoothField :=
  ⟨fun p => NormalizedLocalizedBump.lift (bump ha) p • q,
    (NormalizedLocalizedBump.lift_contDiff (bump ha)).smul contDiff_const,
    fun p n => congrArg (fun c : ℝ => c • q)
      (NormalizedLocalizedBump.lift_periodic (bump ha) p n)⟩

theorem meanForce_mean {a : ℝ} (ha : 0 < a) (q : Plane) :
    physicalMean (meanForce ha q : Plane → Plane) = q := by
  change (∫ p in cell 1, NormalizedLocalizedBump.lift (bump ha) p • q) = q
  rw [integral_smul_const, NormalizedLocalizedBump.lift_integral, one_smul]

def meanProfile {a : ℝ} (ha : 0 < a) (i : Fin 2) : SmoothField :=
  meanForce ha (if i = 0 then (1, 0) else (0, 1))

theorem meanForce_eq_combination {a : ℝ} (ha : 0 < a) (q : Plane) :
    meanForce ha q = q.1 • meanProfile ha 0 + q.2 • meanProfile ha 1 := by
  apply Subtype.ext
  funext p
  change NormalizedLocalizedBump.lift (bump ha) p • q =
    q.1 • (NormalizedLocalizedBump.lift (bump ha) p • ((1, 0) : Plane)) +
      q.2 • (NormalizedLocalizedBump.lift (bump ha) p • ((0, 1) : Plane))
  ext <;> simp [smul_eq_mul] <;> ring

/-- The first seven entries are exactly the fixed seven fields; the
last two are the fixed normalized bump coordinate fields. -/
def actuator {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Fin 9 → SmoothField :=
  Fin.append (PhysicalSevenActuators.actuator ha hR) (meanProfile ha)

@[simp] theorem actuator_first {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    actuator ha hR (Fin.castAdd 2 i) = PhysicalSevenActuators.actuator ha hR i :=
  Fin.append_left _ _ i

@[simp] theorem actuator_last {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 2) :
    actuator ha hR (Fin.natAdd 7 i) = meanProfile ha i := Fin.append_right _ _ i

def physicalSpace {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Submodule ℝ SmoothField :=
  Submodule.span ℝ (Set.range (actuator ha hR))

theorem actuator_mem {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 9) :
    actuator ha hR i ∈ physicalSpace ha hR := Submodule.subset_span ⟨i, rfl⟩

theorem seven_le_physicalSpace {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    PhysicalSevenActuators.physicalSpace ha hR ≤ physicalSpace ha hR := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [← actuator_first ha hR i]
  exact actuator_mem ha hR _

theorem meanProfile_mem {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 2) :
    meanProfile ha i ∈ physicalSpace ha hR := by
  rw [← actuator_last ha hR i]
  exact actuator_mem ha hR _

theorem meanForce_mem {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (q : Plane) :
    meanForce ha q ∈ physicalSpace ha hR := by
  rw [meanForce_eq_combination]
  exact (physicalSpace ha hR).add_mem
    ((physicalSpace ha hR).smul_mem _ (meanProfile_mem ha hR 0))
    ((physicalSpace ha hR).smul_mem _ (meanProfile_mem ha hR 1))

theorem physicalSpace_finiteDimensional {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    FiniteDimensional ℝ (physicalSpace ha hR) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem physicalSpace_finrank_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Module.finrank ℝ (physicalSpace ha hR) ≤ 9 := by
  classical
  apply (finrank_span_le_card (Set.range (actuator ha hR))).trans
  simpa only [Set.toFinset_card, Fintype.card_fin] using Fintype.card_range_le (actuator ha hR)

theorem controlRegion_subset_localizationSet {a : ℝ} (ha : 0 < a) :
    PhysicalGlobalConnections.controlRegion a ⊆ ActuatorLocalization.localizationSet a := by
  rintro q ⟨p, hp, rfl⟩
  refine ⟨p, ?_, rfl⟩
  exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hp).le.trans (by linarith))

theorem meanForce_vanishes_outside {a : ℝ} (ha : 0 < a) (q p : Plane)
    (hp : toTorus p ∉ ActuatorLocalization.localizationSet a) :
    (meanForce ha q : Plane → Plane) p = 0 := by
  change NormalizedLocalizedBump.lift (bump ha) p • q = 0
  rw [NormalizedLocalizedBump.lift_zero_outside (bump ha) p
    (fun h => hp (controlRegion_subset_localizationSet ha h)), zero_smul]

theorem actuator_vanishes_outside {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (i : Fin 9) (p : Plane)
    (hp : toTorus p ∉ ActuatorLocalization.localizationSet a) :
    (actuator ha hR i : Plane → Plane) p = 0 := by
  refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun j => ?_) i
  · rw [actuator_first]
    exact PhysicalSevenActuators.physicalSpace_vanishes_outside ha hR hRa
      _ (PhysicalSevenActuators.actuator_mem ha hR j) p hp
  · rw [actuator_last]
    exact meanForce_vanishes_outside ha _ p hp

/-- Every actual physical combination is supported in the same fixed
localized region, before applying the full Leray projection. -/
theorem physicalSpace_vanishes_outside {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (f : SmoothField) (hf : f ∈ physicalSpace ha hR)
    (p : Plane) (hp : toTorus p ∉ ActuatorLocalization.localizationSet a) :
    (f : Plane → Plane) p = 0 := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact actuator_vanishes_outside ha hR hRa i p hp
  | zero => rfl
  | add u v _ _ hu hv =>
    change (u : Plane → Plane) p + (v : Plane → Plane) p = 0
    rw [hu, hv, add_zero]
  | smul c u _ hu =>
    change c • (u : Plane → Plane) p = 0
    rw [hu, smul_zero]

theorem physicalSpace_quotient_tsupport {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (f : SmoothField) (hf : f ∈ physicalSpace ha hR) :
    tsupport (PhysicalMean.quotient f (smooth f) (periodic f)) ⊆
      ActuatorLocalization.localizationSet a := by
  apply closure_minimal _ (ActuatorLocalization.localizationSet_isClosed a)
  intro q hq
  by_contra hn
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  exact hq (physicalSpace_vanishes_outside ha hR hRa f hf p hn)

end FlowAnalysis.PhysicalNineActuators
