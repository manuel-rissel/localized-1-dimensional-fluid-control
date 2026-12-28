module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteActuators

@[expose] public section

/-!
# Exact localization of the seven actual quotient-torus actuators

The compact planar antecedents of the seven profiles are supported in the
closed product-norm ball of radius `6a`. Here their actual periodizations
are shown to vanish outside the quotient image of that ball: every lattice
summand vanishes there. The image is compact and therefore closed, so this
pointwise statement controls topological support, not just nonzero values.

Both the actual quotient components and the complete vector representatives
are covered, as are finite real combinations. Localization in a specified
control region requires the explicit geometric inclusion of the quotient
image in that region. No numerical radius condition is substituted for it.
-/

noncomputable section

namespace FlowAnalysis.ActuatorLocalization

open Set FourierLeray TorusFourier TorusSobolev TorusSmooth SmoothSobolev
open SobolevLens Periodization PeriodicVortices LocalTorusForcing FiniteActuators

abbrev Plane := ℝ × ℝ

/-- The actual quotient image of the common closed product/max-norm ball. -/
def localizationSet (a : ℝ) : Set Torus :=
  toTorus '' Metric.closedBall (0 : Plane) (6 * a)

theorem localizationSet_isCompact (a : ℝ) : IsCompact (localizationSet a) :=
  (isCompact_closedBall (0 : Plane) (6 * a)).image toTorus_continuous

theorem localizationSet_isClosed (a : ℝ) : IsClosed (localizationSet a) :=
  (localizationSet_isCompact a).isClosed

/-- Outside the quotient image of a support set, every term in the genuine
vector periodization is zero. This assertion needs no nonoverlap margin. -/
theorem periodizeVector_eq_zero_of_notMem_image (u : Plane → Plane) (K : Set Plane)
    (hu : tsupport u ⊆ K) (p : Plane) (hp : toTorus p ∉ toTorus '' K) :
    periodizeVector 1 u p = 0 := by
  have hzero : ∀ n : Lattice, u (p + shift 1 n) = 0 := by
    intro n
    by_contra hn
    exact hp ⟨p + shift 1 n, hu (subset_tsupport u hn), toTorus_shift p n⟩
  unfold periodizeVector periodize
  simp only [hzero, Prod.fst_zero, Prod.snd_zero, finsum_zero]
  rfl

theorem compactProfile_tsupport_subset_closedBall {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 6 * a) (i : Fin 7) :
    tsupport (compactProfile a R i) ⊆ Metric.closedBall (0 : Plane) (6 * a) := by
  intro p hp
  simpa only [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq] using
    compactProfile_tsupport_subset ha hR hRa i hp

theorem physicalProfile_eq_zero_of_notMem_localizationSet {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hRa : R ≤ 6 * a) (i : Fin 7) (p : Plane)
    (hp : toTorus p ∉ localizationSet a) : physicalProfile a R i p = 0 := by
  rw [physicalProfile_eq_periodize ha R i]
  exact periodizeVector_eq_zero_of_notMem_image _ _
    (compactProfile_tsupport_subset_closedBall ha hR hRa i) p hp

/-- The actual smooth quotient realization of each original actuator. -/
def quotientProfile {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) : SmoothVector :=
  ofPeriodicPlanar (physicalProfile a R i) (physicalProfile_contDiff ha hR i)
    (physicalProfile_periodic a R i)

/-- These are representatives of exactly the defined Sobolev
actuators, with no alteration or additional projection. -/
theorem ofSmoothVector_quotientProfile (m : ℕ) {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (i : Fin 7) :
    ofSmoothVector m (quotientProfile ha hR i) = profile m ha hR i := rfl

theorem quotientProfile_component_eq_zero_of_notMem_localizationSet {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hRa : R ≤ 6 * a) (i : Fin 7) (j : Fin 2)
    (q : Torus) (hq : q ∉ localizationSet a) : (quotientProfile ha hR i j).val q = 0 := by
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  have hz := physicalProfile_eq_zero_of_notMem_localizationSet ha hR hRa i p hq
  fin_cases j
  · change ((physicalProfile a R i p).1 : ℂ) = 0
    rw [hz]
    rfl
  · change ((physicalProfile a R i p).2 : ℂ) = 0
    rw [hz]
    rfl

/-- Componentwise topological support on the actual quotient torus. -/
theorem quotientProfile_component_tsupport_subset {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 6 * a) (i : Fin 7) (j : Fin 2) :
    tsupport (quotientProfile ha hR i j).val ⊆ localizationSet a := by
  apply closure_minimal _ (localizationSet_isClosed a)
  intro q hq
  by_contra hn
  exact hq (quotientProfile_component_eq_zero_of_notMem_localizationSet ha hR hRa i j q hn)

theorem quotientProfile_component_tsupport_subset_control {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 6 * a) (ω : Set Torus)
    (hω : localizationSet a ⊆ ω) (i : Fin 7) (j : Fin 2) :
    tsupport (quotientProfile ha hR i j).val ⊆ ω :=
  (quotientProfile_component_tsupport_subset ha hR hRa i j).trans hω

theorem quotientProfile_eq_zero_of_notMem_localizationSet {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hRa : R ≤ 6 * a) (i : Fin 7)
    (q : Torus) (hq : q ∉ localizationSet a) :
    vectorContinuous (quotientProfile ha hR i) q = 0 := by
  apply PiLp.ext
  intro j
  exact quotientProfile_component_eq_zero_of_notMem_localizationSet ha hR hRa i j q hq

/-- Localization also holds for the complete continuous vector field, not
only for its two scalar components. -/
theorem quotientProfile_tsupport_subset {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 6 * a) (i : Fin 7) :
    tsupport (vectorContinuous (quotientProfile ha hR i)) ⊆ localizationSet a := by
  apply closure_minimal _ (localizationSet_isClosed a)
  intro q hq
  by_contra hn
  exact hq (quotientProfile_eq_zero_of_notMem_localizationSet ha hR hRa i q hn)

theorem quotientProfile_tsupport_subset_control {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 6 * a) (ω : Set Torus)
    (hω : localizationSet a ⊆ ω) (i : Fin 7) :
    tsupport (vectorContinuous (quotientProfile ha hR i)) ⊆ ω :=
  (quotientProfile_tsupport_subset ha hR hRa i).trans hω

/-- An arbitrary real linear combination of the actual seven continuous
quotient representatives. The coefficients can be chosen at each time. -/
def combinationContinuous {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (c : Fin 7 → ℝ) : C(Torus, Coefficient) where
  toFun q := ∑ i : Fin 7, c i • vectorContinuous (quotientProfile ha hR i) q
  continuous_toFun := by
    apply continuous_finsetSum
    intro i _
    exact (vectorContinuous (quotientProfile ha hR i)).continuous.const_smul (c i)

theorem combinationContinuous_tsupport_subset {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 6 * a) (c : Fin 7 → ℝ) :
    tsupport (combinationContinuous ha hR c) ⊆ localizationSet a := by
  apply closure_minimal _ (localizationSet_isClosed a)
  intro q hq
  by_contra hn
  apply hq
  change (∑ i : Fin 7, c i • vectorContinuous (quotientProfile ha hR i) q) = 0
  apply Finset.sum_eq_zero
  intro i _
  rw [quotientProfile_eq_zero_of_notMem_localizationSet ha hR hRa i q hn, smul_zero]

theorem combinationContinuous_tsupport_subset_control {a R : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 6 * a) (ω : Set Torus)
    (hω : localizationSet a ⊆ ω) (c : Fin 7 → ℝ) :
    tsupport (combinationContinuous ha hR c) ⊆ ω :=
  (combinationContinuous_tsupport_subset ha hR hRa c).trans hω

end FlowAnalysis.ActuatorLocalization
