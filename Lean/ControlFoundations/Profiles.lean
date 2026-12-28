module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicCutoffs

public import ControlFoundations.LocalSeeds
public import FlowAnalysis.ActuatorLocalization
public import FlowAnalysis.PhysicalTranslation
public import FlowAnalysis.ConstructedSmoothEvolution

/-!
# The two summands of the single velocity profile

The physical χ is evaluated at the radius on the 2π-period chart.
The outer field is rigid up to 2a and supported up to 5a/2.
The medium field is rigid up to a/20 and supported up to a/10.
The seed has radius a/1000 and coefficient λ(1 − r²/r₀²).
Here a denotes the chart scale after dividing lengths by 2π.

The summands are independent of viscosity and data. We verify smoothness,
solenoidality, vanishing mean, dimension and localization here. Their sum
is the only actuator in the one-profile theorem. The auxiliary span below
is used to study the summands before passing to the rank-one family.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.Profiles
open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalStress PhysicalPhaseSpace LargePeriodicStationarity PeriodicVortices
open CoreTransportSobolev TranslatedInteractions PhysicalTranslatedInteractions
open PhysicalMean

abbrev Plane := ℝ × ℝ

def large {s : ℝ} (hs : 0 < s) (c : Plane) : SmoothField :=
  ⟨PeriodicCutoffs.periodicLarge false s c, PeriodicCutoffs.periodicLarge_contDiff false hs c, PeriodicCutoffs.periodicLarge_periodic false s c⟩

def outerField {s : ℝ} (hs : 0 < s) (c : Plane) : SmoothField :=
  ⟨PeriodicCutoffs.periodicLarge true s c, PeriodicCutoffs.periodicLarge_contDiff true hs c, PeriodicCutoffs.periodicLarge_periodic true s c⟩

def composite {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (c d : Plane) : SmoothField :=
  large hs c + centeredField hR d

def anchor (a : ℝ) : Plane := (a,0)
def seedCenter (a : ℝ) : Plane := (a/2,a*Real.sqrt 3/2)

/-- The two smooth periodic summands on the unit torus. Scaling the
period is handled independently of this spatial construction. -/
def profile {a : ℝ} (ha : 0 < a) : Fin 2 → SmoothField :=
  ![outerField (show 0 < a/2 by positivity) 0,
    composite (show 0 < a/50 by positivity) (show 0 < a/1000 by positivity)
      (anchor a) (seedCenter a)]

def controlSpace {a : ℝ} (ha : 0 < a) : Submodule ℝ SmoothField :=
  Submodule.span ℝ (Set.range (profile ha))

theorem profile_mem {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    profile ha i ∈ controlSpace ha := Submodule.subset_span ⟨i,rfl⟩

instance {a : ℝ} (ha : 0 < a) : FiniteDimensional ℝ (controlSpace ha) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem dimension_le_two {a : ℝ} (ha : 0 < a) :
    Module.finrank ℝ (controlSpace ha) ≤ 2 := by
  classical
  apply (finrank_span_le_card (Set.range (profile ha))).trans
  simpa only [Set.toFinset_card, Fintype.card_fin] using
    Fintype.card_range_le (profile ha)

theorem large_solenoidal {s : ℝ} (hs : 0 < s) (c : Plane) :
    large hs c ∈ solenoidalFields := PeriodicCutoffs.periodicLarge_divergence false hs c

theorem outerField_solenoidal {s : ℝ} (hs : 0 < s) (c : Plane) :
    outerField hs c ∈ solenoidalFields := PeriodicCutoffs.periodicLarge_divergence true hs c

theorem composite_solenoidal {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (c d : Plane) :
    composite hs hR c d ∈ solenoidalFields :=
  solenoidalFields.add_mem
    (large_solenoidal hs c)
    (centeredVortex_divergence zero_lt_one hR d)

theorem profile_solenoidal {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    profile ha i ∈ solenoidalFields := by
  fin_cases i
  · exact outerField_solenoidal (by positivity) 0
  · exact composite_solenoidal _ _ _ _

theorem controlSpace_solenoidal {a : ℝ} (ha : 0 < a) :
    controlSpace ha ≤ solenoidalFields := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact profile_solenoidal ha i

theorem large_mean_zero {s : ℝ} (hs : 0 < s) (c : Plane) :
    physicalMean (large hs c) = 0 :=
  (physicalMean_zero_iff 0 _ (smooth _) (periodic _)).mpr
    (PeriodicCutoffs.periodicLarge_mean_zero false 0 hs c)

theorem outerField_mean_zero {s : ℝ} (hs : 0 < s) (c : Plane) :
    physicalMean (outerField hs c) = 0 :=
  (physicalMean_zero_iff 0 _ (smooth _) (periodic _)).mpr
    (PeriodicCutoffs.periodicLarge_mean_zero true 0 hs c)

theorem seed_mean_zero {R : ℝ} (hR : 0 < R) (d : Plane) :
    physicalMean (centeredField hR d) = 0 := by
  apply (physicalMean_zero_iff 0 _ (smooth _) (periodic _)).mpr
  apply ActuatorMean.planarSobolev_mean_zero_of_periodize 0 _ _
    (smooth _) (periodic _)
    (translate_contDiff d (Cutoff.smallW_contDiff R))
    (ControlFoundations.LocalSeeds.translated_compact hR d) rfl
  · change (∫ p : Plane, (Cutoff.smallW R (p-d)).1) = 0
    rw [integral_sub_right_eq_self (fun p : Plane => (Cutoff.smallW R p).1) d]
    exact (VortexMoments.seed_component_integrals_zero R).1
  · change (∫ p : Plane, (Cutoff.smallW R (p-d)).2) = 0
    rw [integral_sub_right_eq_self (fun p : Plane => (Cutoff.smallW R p).2) d]
    exact (VortexMoments.seed_component_integrals_zero R).2

theorem composite_mean_zero {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (c d : Plane) :
    physicalMean (composite hs hR c d) = 0 := by
  change physicalMean (fun p => (large hs c : Plane → Plane) p +
    (centeredField hR d : Plane → Plane) p) = 0
  rw [physicalMean_add (large hs c) (centeredField hR d)
      (smooth (large hs c)).continuous (smooth (centeredField hR d)).continuous,
    large_mean_zero,seed_mean_zero,add_zero]

theorem profile_mean_zero {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    physicalMean (profile ha i) = 0 := by
  fin_cases i
  · exact outerField_mean_zero (by positivity) 0
  · exact composite_mean_zero _ _ _ _

/-- Two fields with the same medium-vortex part differ by the corresponding
small vortices, independently of any support argument. -/
theorem subtract_composites {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (c d e : Plane) :
    composite hs hR c d - composite hs hR c e =
      centeredField hR d - centeredField hR e := by
  simp only [composite,add_sub_add_left_eq_sub]

def region (a : ℝ) : Set TorusFourier.Torus :=
  LocalTorusForcing.toTorus '' Metric.closedBall (0 : Plane) (3*a)

theorem region_closed (a : ℝ) : IsClosed (region a) :=
  ((isCompact_closedBall (0 : Plane) (3*a)).image
    LocalTorusForcing.toTorus_continuous).isClosed

theorem large_compact_support {s b : ℝ} (hs : 0 < s) (c : Plane)
    (hc : 5*s+‖c‖ ≤ b) :
    tsupport (RadialCutoffs.largeV false s c.1 c.2) ⊆ Metric.closedBall (0 : Plane) b := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  have hn : RadialCutoffs.largeV false s 0 0 (p-c) ≠ 0 := by
    change RadialCutoffs.largeV false s c.1 c.2 p ≠ 0 at hp
    rw [PeriodicCutoffs.largeV_eq_translate] at hp
    exact hp
  have h := PeriodicCutoffs.largeV_centered_support_norm false hs (p-c) hn
  have ht : ‖p‖ ≤ ‖p-c‖+‖c‖ := by simpa using norm_add_le (p-c) c
  simpa only [Metric.mem_closedBall,dist_zero_right] using (ht.trans (by linarith))

theorem outerField_compact_support {s b : ℝ} (hs : 0 < s) (c : Plane)
    (hc : 5*s+‖c‖ ≤ b) :
    tsupport (RadialCutoffs.largeV true s c.1 c.2) ⊆ Metric.closedBall (0 : Plane) b := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  have hn : RadialCutoffs.largeV true s 0 0 (p-c) ≠ 0 := by
    change RadialCutoffs.largeV true s c.1 c.2 p ≠ 0 at hp
    rw [PeriodicCutoffs.largeV_eq_translate] at hp
    exact hp
  have h := PeriodicCutoffs.largeV_centered_support_norm true hs (p-c) hn
  have ht : ‖p‖ ≤ ‖p-c‖+‖c‖ := by simpa using norm_add_le (p-c) c
  simpa only [Metric.mem_closedBall,dist_zero_right] using (ht.trans (by linarith))

theorem seed_compact_support {R b : ℝ} (hR : 0 < R) (d : Plane)
    (hd : R+‖d‖ ≤ b) :
    tsupport (TranslatedInteractions.translate d (Cutoff.smallW R)) ⊆
      Metric.closedBall (0 : Plane) b := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  have h := smallW_support_norm hR (p-d) hp
  have ht : ‖p‖ ≤ ‖p-d‖+‖d‖ := by simpa using norm_add_le (p-d) d
  simpa only [Metric.mem_closedBall,dist_zero_right] using (ht.trans (by linarith))

theorem large_zero_outside {s a : ℝ} (hs : 0 < s) (c : Plane)
    (hc : 5*s+‖c‖ ≤ 3*a) (p : Plane)
    (hp : LocalTorusForcing.toTorus p ∉ region a) : (large hs c : Plane → Plane) p = 0 :=
  ActuatorLocalization.periodizeVector_eq_zero_of_notMem_image _ _
    (large_compact_support hs c hc) p hp

theorem outerField_zero_outside {s a : ℝ} (hs : 0 < s) (c : Plane)
    (hc : 5*s+‖c‖ ≤ 3*a) (p : Plane)
    (hp : LocalTorusForcing.toTorus p ∉ region a) : (outerField hs c : Plane → Plane) p = 0 :=
  ActuatorLocalization.periodizeVector_eq_zero_of_notMem_image _ _
    (outerField_compact_support hs c hc) p hp

theorem seed_zero_outside {R a : ℝ} (hR : 0 < R) (d : Plane)
    (hd : R+‖d‖ ≤ 3*a) (p : Plane)
    (hp : LocalTorusForcing.toTorus p ∉ region a) :
    (centeredField hR d : Plane → Plane) p = 0 :=
  ActuatorLocalization.periodizeVector_eq_zero_of_notMem_image _ _
    (seed_compact_support hR d hd) p hp

theorem anchor_norm {a : ℝ} (ha : 0 < a) : ‖anchor a‖ = a := by
  simp [anchor,Prod.norm_def,Real.norm_eq_abs,abs_of_pos ha,ha.le]

theorem seedCenter_norm_le {a : ℝ} (ha : 0 < a) : ‖seedCenter a‖ ≤ a := by
  have hs₀ := Real.sqrt_nonneg (3:ℝ)
  have hs₂ : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [seedCenter,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a/2),
    abs_of_nonneg (by positivity : 0 ≤ a*Real.sqrt 3/2)]
  constructor
  · linarith
  · nlinarith

theorem profile_zero_outside {a : ℝ} (ha : 0 < a) (i : Fin 2) (p : Plane)
    (hp : LocalTorusForcing.toTorus p ∉ region a) :
    (profile ha i : Plane → Plane) p = 0 := by
  fin_cases i
  · apply outerField_zero_outside (by positivity) 0 _ p hp
    simp only [norm_zero,add_zero]
    linarith
  · change (large (show 0 < a/50 by positivity) (anchor a) : Plane → Plane) p +
      (centeredField (show 0 < a/1000 by positivity) (seedCenter a) : Plane → Plane) p = 0
    have h₁ := large_zero_outside (show 0 < a/50 by positivity) (anchor a)
      (by rw [anchor_norm ha]; linarith) p hp
    have h₃ := seed_zero_outside (show 0 < a/1000 by positivity) (seedCenter a)
      (by linarith [seedCenter_norm_le ha]) p hp
    rw [h₁,h₃,add_zero]

/-- The actual topological support of each quotient profile is localized. -/
theorem profile_quotient_support {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    tsupport (quotient (profile ha i) (smooth _) (periodic _)) ⊆ region a := by
  apply closure_minimal _ (region_closed a)
  intro q hq
  by_contra hn
  obtain ⟨p,rfl⟩ := LocalTorusForcing.toTorus_surjective q
  exact hq (profile_zero_outside ha i p hn)

/-- The auxiliary Navier–Stokes reachability relation for the span
of the two summands, using the already constructed smooth constant-force solutions. -/
def system (ν : ℝ) (hν : 0 < ν) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Reachability (Sobolev (m : ℝ)) :=
  PhysicalControlReachability.reachability
    (ConstructedSmoothEvolution.constantForce ν hν).toFreeData m (controlSpace ha)

/-- Direct pulses in either of the two physical profiles give available
increments. The argument uses existence for constant forcing and
the small-time pulse limit. -/
theorem profile_available (ν : ℝ) (hν : 0 < ν) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (i : Fin 2) : (system ν hν m ha).Available (realize m (profile ha i)) :=
  DirectPhysicalAvailability.available_realize_of_solenoidal
    (ConstructedSmoothEvolution.constantForce ν hν).toFreeData
    (ConstructedSmoothEvolution.constantForce ν hν) m (controlSpace ha) hν.le
    (profile ha i) (profile_mem ha i) (profile_solenoidal ha i)

/-- Every increment in the original two-dimensional span is available. -/
theorem span_available (ν : ℝ) (hν : 0 < ν) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (controlSpace ha).map (realize m) ≤ (system ν hν m ha).availableSubmodule := by
  rw [controlSpace,Submodule.map_span,← Set.range_comp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact profile_available ν hν m ha i

end ControlFoundations.Profiles
