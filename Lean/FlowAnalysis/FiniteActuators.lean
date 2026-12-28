module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ViscousProfiles
public import FlowAnalysis.LargePeriodicStationarity
public import FlowAnalysis.PhysicalQuadratic

@[expose] public section

/-!
# The seven actual localized actuator profiles

The physical family consists of the three large periodic cutoff vortices,
their actual negative Laplacians, and the centered small seed. Every member
is smooth, periodic and solenoidal. It is the periodization of a compact
physical profile supported in the common closed product-norm ball of radius
6a, provided 0 < R <= 6a. The seven-dimensional bound is an upper bound, not
an assertion of linear independence.

The extended space adds the three actual Leray-projected mixed interactions.
These virtual directions need not be spatially localized; no availability
or nonlinear control realization is asserted in this file.
-/

noncomputable section

namespace FlowAnalysis.FiniteActuators

open Set Cutoff PhysicalStress Periodization PeriodicVortices TranslatedInteractions
open TorusSobolev SmoothSobolev SobolevLens TorusSolenoidal CoreTransportSobolev
open ViscousProfiles LargePeriodicStationarity PeriodicCoreField

abbrev Plane := ℝ × ℝ

def physicalProfile (a R : ℝ) : Fin 7 → Plane → Plane :=
  ![periodicLarge a 0, periodicLarge a (a, 0), periodicLarge a (0, a),
    negativeLaplacian (periodicLarge a 0),
    negativeLaplacian (periodicLarge a (a, 0)),
    negativeLaplacian (periodicLarge a (0, a)), centeredVortex 1 R 0]

def compactProfile (a R : ℝ) : Fin 7 → Plane → Plane :=
  ![largeV a 0 0, largeV a a 0, largeV a 0 a,
    negativeLaplacian (largeV a 0 0), negativeLaplacian (largeV a a 0),
    negativeLaplacian (largeV a 0 a), smallW R]

theorem physicalProfile_contDiff {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalProfile a R i) := by
  fin_cases i
  · exact periodicLarge_contDiff ha 0
  · exact periodicLarge_contDiff ha (a, 0)
  · exact periodicLarge_contDiff ha (0, a)
  · exact negativeLaplacian_contDiff (periodicLarge_contDiff ha 0)
  · exact negativeLaplacian_contDiff (periodicLarge_contDiff ha (a, 0))
  · exact negativeLaplacian_contDiff (periodicLarge_contDiff ha (0, a))
  · exact centeredVortex_contDiff zero_lt_one hR 0

theorem physicalProfile_periodic (a R : ℝ) (i : Fin 7) (p : Plane) (n : Lattice) :
    physicalProfile a R i (p + shift 1 n) = physicalProfile a R i p := by
  fin_cases i
  · exact periodicLarge_periodic a 0 p n
  · exact periodicLarge_periodic a (a, 0) p n
  · exact periodicLarge_periodic a (0, a) p n
  · exact negativeLaplacian_periodic (periodicLarge_periodic a 0) p n
  · exact negativeLaplacian_periodic (periodicLarge_periodic a (a, 0)) p n
  · exact negativeLaplacian_periodic (periodicLarge_periodic a (0, a)) p n
  · exact centeredVortex_shift 1 R 0 p n

theorem physicalProfile_divergence {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (i : Fin 7) (p : Plane) : divergence (physicalProfile a R i) p = 0 := by
  fin_cases i
  · exact periodicLarge_divergence ha 0 p
  · exact periodicLarge_divergence ha (a, 0) p
  · exact periodicLarge_divergence ha (0, a) p
  · exact negativeLaplacian_divergence _ (periodicLarge_contDiff ha 0)
      (periodicLarge_periodic a 0) (periodicLarge_divergence ha 0) p
  · exact negativeLaplacian_divergence _ (periodicLarge_contDiff ha (a, 0))
      (periodicLarge_periodic a (a, 0)) (periodicLarge_divergence ha (a, 0)) p
  · exact negativeLaplacian_divergence _ (periodicLarge_contDiff ha (0, a))
      (periodicLarge_periodic a (0, a)) (periodicLarge_divergence ha (0, a)) p
  · exact centeredVortex_divergence zero_lt_one hR 0 p

theorem compactProfile_contDiff {a : ℝ} (ha : 0 < a) (R : ℝ) (i : Fin 7) :
    ContDiff ℝ (⊤ : ℕ∞) (compactProfile a R i) := by
  fin_cases i
  · exact largeV_contDiff ha 0 0
  · exact largeV_contDiff ha a 0
  · exact largeV_contDiff ha 0 a
  · exact negativeLaplacian_contDiff (largeV_contDiff ha 0 0)
  · exact negativeLaplacian_contDiff (largeV_contDiff ha a 0)
  · exact negativeLaplacian_contDiff (largeV_contDiff ha 0 a)
  · exact smallW_contDiff R

theorem compactProfile_hasCompactSupport {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (i : Fin 7) : HasCompactSupport (compactProfile a R i) := by
  fin_cases i
  · exact largeV_hasCompactSupport ha 0 0
  · exact largeV_hasCompactSupport ha a 0
  · exact largeV_hasCompactSupport ha 0 a
  · exact negativeLaplacian_hasCompactSupport (largeV_hasCompactSupport ha 0 0)
  · exact negativeLaplacian_hasCompactSupport (largeV_hasCompactSupport ha a 0)
  · exact negativeLaplacian_hasCompactSupport (largeV_hasCompactSupport ha 0 a)
  · exact smallW_hasCompactSupport hR

theorem physicalProfile_eq_periodize {a : ℝ} (ha : 0 < a) (R : ℝ) (i : Fin 7) :
    physicalProfile a R i = periodizeVector 1 (compactProfile a R i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact negativeLaplacian_periodize zero_lt_one (largeV_hasCompactSupport ha 0 0)
      (largeV_contDiff ha 0 0)
  · exact negativeLaplacian_periodize zero_lt_one (largeV_hasCompactSupport ha a 0)
      (largeV_contDiff ha a 0)
  · exact negativeLaplacian_periodize zero_lt_one (largeV_hasCompactSupport ha 0 a)
      (largeV_contDiff ha 0 a)
  · change periodizeVector 1 (TranslatedInteractions.translate 0 (smallW R)) =
      periodizeVector 1 (smallW R)
    congr 1
    funext p
    simp only [TranslatedInteractions.translate, sub_zero]

theorem compactProfile_support_bound {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (i : Fin 7) (p : Plane) (hp : compactProfile a R i p ≠ 0) :
    ‖p‖ ≤ 6 * a := by
  have h₀ : ‖(0 : Plane)‖ ≤ a := by simpa using ha.le
  have h₁ : ‖(a, (0 : ℝ))‖ ≤ a := by
    simp only [norm_prod_le_iff, Real.norm_eq_abs, abs_of_pos ha, abs_zero]
    exact ⟨le_rfl, ha.le⟩
  have h₂ : ‖((0 : ℝ), a)‖ ≤ a := by
    simp only [norm_prod_le_iff, Real.norm_eq_abs, abs_of_pos ha, abs_zero]
    exact ⟨ha.le, le_rfl⟩
  fin_cases i
  · exact largeV_support_norm_le ha 0 p h₀ hp
  · exact largeV_support_norm_le ha (a, 0) p h₁ hp
  · exact largeV_support_norm_le ha (0, a) p h₂ hp
  · exact negativeLaplacian_support_bound (fun q hq => largeV_support_norm_le ha 0 q h₀ hq) p hp
  · exact negativeLaplacian_support_bound (fun q hq => largeV_support_norm_le ha (a, 0) q h₁ hq) p hp
  · exact negativeLaplacian_support_bound (fun q hq => largeV_support_norm_le ha (0, a) q h₂ hq) p hp
  · exact (smallW_support_norm hR p hp).trans hRa

theorem compactProfile_tsupport_subset {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (i : Fin 7) :
    tsupport (compactProfile a R i) ⊆ {p | ‖p‖ ≤ 6 * a} :=
  closure_minimal (fun p hp => compactProfile_support_bound ha hR hRa i p hp)
    (isClosed_le continuous_norm continuous_const)

/-- The seven genuine H^m actuator profiles. -/
def profile (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    Sobolev (m : ℝ) :=
  planarSobolev m (physicalProfile a R i) (physicalProfile_contDiff ha hR i)
    (physicalProfile_periodic a R i)

theorem projection_profile (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    projection (m : ℝ) (profile m ha hR i) = profile m ha hR i :=
  projection_ofSmoothVector_of_divergence_zero m _
    (ofPeriodicPlanar_hasZeroDivergence _ _ _ (physicalProfile_divergence ha hR i))

def actuatorSpace (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Submodule ℝ (Sobolev (m : ℝ)) := Submodule.span ℝ (Set.range (profile m ha hR))

theorem profile_mem_actuatorSpace (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (i : Fin 7) : profile m ha hR i ∈ actuatorSpace m ha hR :=
  Submodule.subset_span ⟨i, rfl⟩

theorem actuatorSpace_finiteDimensional (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    FiniteDimensional ℝ (actuatorSpace m ha hR) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem actuatorSpace_finrank_le (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Module.finrank ℝ (actuatorSpace m ha hR) ≤ 7 := by
  classical
  apply (finrank_span_le_card (Set.range (profile m ha hR))).trans
  simpa only [Set.toFinset_card, Fintype.card_fin] using
    Fintype.card_range_le (profile m ha hR)

def mixedProfile (m : ℕ) {a : ℝ} (ha : 0 < a) (c d : Plane) : Sobolev (m : ℝ) :=
  projectedMixed m (periodicLarge a c) (periodicLarge a d)
    (periodicLarge_contDiff ha c) (periodicLarge_contDiff ha d)
    (periodicLarge_periodic a c) (periodicLarge_periodic a d)

def extendedProfile (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Fin 10 → Sobolev (m : ℝ) :=
  ![profile m ha hR 0, profile m ha hR 1, profile m ha hR 2,
    profile m ha hR 3, profile m ha hR 4, profile m ha hR 5, profile m ha hR 6,
    mixedProfile m ha 0 (a, 0), mixedProfile m ha 0 (0, a),
    mixedProfile m ha (a, 0) (0, a)]

def extendedSpace (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Submodule ℝ (Sobolev (m : ℝ)) := Submodule.span ℝ (Set.range (extendedProfile m ha hR))

theorem extendedProfile_mem (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (i : Fin 10) : extendedProfile m ha hR i ∈ extendedSpace m ha hR :=
  Submodule.subset_span ⟨i, rfl⟩

theorem actuatorSpace_le_extendedSpace (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    actuatorSpace m ha hR ≤ extendedSpace m ha hR := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact extendedProfile_mem m ha hR 0
  · exact extendedProfile_mem m ha hR 1
  · exact extendedProfile_mem m ha hR 2
  · exact extendedProfile_mem m ha hR 3
  · exact extendedProfile_mem m ha hR 4
  · exact extendedProfile_mem m ha hR 5
  · exact extendedProfile_mem m ha hR 6

theorem extendedSpace_finiteDimensional (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    FiniteDimensional ℝ (extendedSpace m ha hR) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem extendedSpace_finrank_le (m : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Module.finrank ℝ (extendedSpace m ha hR) ≤ 10 := by
  classical
  apply (finrank_span_le_card (Set.range (extendedProfile m ha hR))).trans
  simpa only [Set.toFinset_card, Fintype.card_fin] using
    Fintype.card_range_le (extendedProfile m ha hR)

end FlowAnalysis.FiniteActuators
