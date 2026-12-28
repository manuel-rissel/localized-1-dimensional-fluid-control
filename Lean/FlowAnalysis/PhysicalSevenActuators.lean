module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalQuadraticControl
public import FlowAnalysis.DirectPhysicalAvailability
public import FlowAnalysis.PhysicalControlMomentum
public import FlowAnalysis.ActuatorLocalization

@[expose] public section

/-!
# The fixed seven physical actuators and their actual quadratic extension

The physical actuator space is defined before choosing a Sobolev order or
viscosity. It is the real span of the seven original actual smooth periodic
profiles. Its realization is exactly the Fourier Sobolev actuator
space, and every physical member is solenoidal, has zero mean, and vanishes
outside the same explicitly localized quotient set.

The direct-pulse and shifted-free arguments prove availability of all
ten extended directions for the actual seven-actuator reachability relation.
Only the separately exposed standard constant-force solution data and
continuous compatible free endpoint map remain hypotheses. No pulse limit,
high bound on the unknown state, available generator, or abstract
reachability law is assumed in the final extension theorem.

This is the initial quadratic extension. It does not prove availability of
all translated vortices, local universality, endpoint replacement or final
Navier--Stokes controllability.
-/

noncomputable section

namespace FlowAnalysis.PhysicalSevenActuators

open Set RealSmoothSobolev TorusSobolev CoreTransportSobolev PhysicalStress
open FiniteActuators PhysicalPhaseSpace PhysicalControlReachability

abbrev Plane := ℝ × ℝ

/-- The original physical profile, retaining its literal spatial function. -/
def actuator {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) : SmoothField :=
  ⟨physicalProfile a R i, physicalProfile_contDiff ha hR i,
    physicalProfile_periodic a R i⟩

/-- One fixed physical span, with no viscosity, order, time, accuracy or
endpoint field in its definition. -/
def physicalSpace {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Submodule ℝ SmoothField :=
  Submodule.span ℝ (Set.range (actuator ha hR))

theorem actuator_mem {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    actuator ha hR i ∈ physicalSpace ha hR := Submodule.subset_span ⟨i, rfl⟩

@[simp] theorem realize_actuator (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    realize m (actuator ha hR i) = profile m ha hR i := rfl

theorem actuator_divergence {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) (x : Plane) :
    divergence (actuator ha hR i : Plane → Plane) x = 0 :=
  physicalProfile_divergence ha hR i x

theorem physicalSpace_finiteDimensional {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    FiniteDimensional ℝ (physicalSpace ha hR) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem physicalSpace_finrank_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Module.finrank ℝ (physicalSpace ha hR) ≤ 7 := by
  classical
  apply (finrank_span_le_card (Set.range (actuator ha hR))).trans
  simpa only [Set.toFinset_card, Fintype.card_fin] using
    Fintype.card_range_le (actuator ha hR)

/-- The same physical space realizes to the checked Sobolev
actuator span at every order. -/
theorem realize_physicalSpace (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (physicalSpace ha hR).map (realize m) = actuatorSpace m ha hR := by
  rw [physicalSpace, Submodule.map_span, ← Set.range_comp]
  rfl

theorem physicalSpace_le_solenoidal {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    physicalSpace ha hR ≤ solenoidalFields := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact actuator_divergence ha hR i

theorem physicalSpace_mean_zero {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (f : SmoothField) (hf : f ∈ physicalSpace ha hR) :
    PhysicalMean.physicalMean (f : Plane → Plane) = 0 := by
  apply (PhysicalMean.physicalMean_zero_iff 0 f (smooth f) (periodic f)).mpr
  apply ActuatorMean.actuatorSpace_mean_zero 0 ha hR
  rw [← realize_physicalSpace]
  exact ⟨f, hf, rfl⟩

/-- Every member of the physical actuator span is localized before applying
any projection, with the same geometric support set for all coefficients. -/
theorem physicalSpace_vanishes_outside {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (f : SmoothField) (hf : f ∈ physicalSpace ha hR)
    (p : Plane) (hp : LocalTorusForcing.toTorus p ∉ ActuatorLocalization.localizationSet a) :
    (f : Plane → Plane) p = 0 := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact ActuatorLocalization.physicalProfile_eq_zero_of_notMem_localizationSet ha hR hRa i p hp
  | zero => rfl
  | add u v _ _ hu hv =>
    change (u : Plane → Plane) p + (v : Plane → Plane) p = 0
    rw [hu, hv, add_zero]
  | smul c u _ hu =>
    change c • (u : Plane → Plane) p = 0
    rw [hu, smul_zero]

/-- This is actual physical finite-word reachability under the original
seven fixed actuators. Only standard constant-force data supply short idle. -/
def system {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν) (m : ℕ)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Reachability (Sobolev (m : ℝ)) :=
  reachability C.toFreeData m (physicalSpace ha hR)

/-- Direct availability of each original actuator is a derived pulse
theorem for the actual physical relation. -/
theorem available_profile {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (hν : 0 ≤ ν) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    (system C m ha hR).Available (profile m ha hR i) :=
  DirectPhysicalAvailability.available_realize_of_solenoidal C.toFreeData C m
    (physicalSpace ha hR) hν (actuator ha hR i) (actuator_mem ha hR i)
    (actuator_divergence ha hR i)

theorem actuatorSpace_le_available {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (hν : 0 ≤ ν) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    actuatorSpace m ha hR ≤ (system C m ha hR).availableSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact available_profile C m hν ha hR i

/-- All ten extended directions are actually available from the original
seven physical actuators. The remaining hypotheses are precisely standard
solution data and continuity/identification of their free endpoint map. -/
theorem available_extendedProfile {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (hν : 0 ≤ ν) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) (i : Fin 10) :
    (system C m ha hR).Available (extendedProfile m ha hR i) :=
  PhysicalAvailability.available_extendedProfile m (system C m ha hR) Φ
    (free_reaches C.toFreeData m (physicalSpace ha hR) Φ hΦ) hcontinuous
    (PhysicalQuadraticControl.shifted_limit C.toFreeData m (physicalSpace ha hR) Φ hΦ hν)
    ha hR hsmall (available_profile C m hν ha hR) i

theorem extendedSpace_le_available {ν : ℝ} (C : DirectPhysicalAvailability.ConstantForceData ν)
    (m : ℕ) (hν : 0 ≤ ν) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t)) :
    extendedSpace m ha hR ≤ (system C m ha hR).availableSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact available_extendedProfile C m hν ha hR hsmall Φ hΦ hcontinuous i

/-- Conservation of the actual physical mean holds for every finite
controlled word in the original actuator space, without a conservation
axiom or a separately supplied reachability invariant. -/
theorem reaches_momentum_conserved {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν) (m : ℕ)
    {a R T : ℝ} (ha : 0 < a) (hR : 0 < R) {x y : Sobolev (m : ℝ)}
    (h : (system C m ha hR).reaches T x y) :
    PhysicalControlMomentum.momentum m y = PhysicalControlMomentum.momentum m x :=
  PhysicalControlMomentum.reaches_momentum_conserved h (physicalSpace_mean_zero ha hR)

theorem available_momentum_zero {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν) (m : ℕ)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {h : Sobolev (m : ℝ)}
    (hh : (system C m ha hR).Available h) : PhysicalControlMomentum.momentum m h = 0 :=
  PhysicalControlMomentum.available_momentum_zero C.toFreeData m (physicalSpace ha hR)
    (physicalSpace_mean_zero ha hR) hh

end FlowAnalysis.PhysicalSevenActuators
