module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalTranslation
public import FlowAnalysis.PhysicalNineActuators
public import FlowAnalysis.PhysicalTranslatedControl
public import FlowAnalysis.ControlRegionGeometry

@[expose] public section

/-!
# Fixed translated seven- and nine-profile physical actuator families

The profiles are literal spatial translates of the original physical
profiles. Their actual physical spans equal the mapped spaces used by
translated solution arcs. The dimension bounds refer to those physical
spans, before choosing a viscosity, Sobolev order, trajectory or accuracy.

Every profile and every physical combination vanishes outside the same
translated closed quotient support set. Closedness upgrades pointwise
vanishing to the claimed topological-support containment. The seven-profile
family remains pointwise solenoidal and has zero physical mean. No such
zero-mean assertion is made for the two additional mean-control profiles.
-/

noncomputable section

namespace FlowAnalysis.TranslatedActuatorProfiles

open Set RealSmoothSobolev LocalTorusForcing TorusFourier PhysicalMean
open PhysicalActuatorCoefficients

abbrev Plane := ℝ × ℝ

def seven (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Fin 7 → SmoothField :=
  fun i => PhysicalTranslation.translate z (PhysicalSevenActuators.actuator ha hR i)

def nine (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Fin 9 → SmoothField :=
  fun i => PhysicalTranslation.translate z (PhysicalNineActuators.actuator ha hR i)

theorem seven_space_eq (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    physicalSpan (seven z ha hR) =
      PhysicalTranslatedControl.space z (PhysicalSevenActuators.physicalSpace ha hR) := by
  unfold seven physicalSpan PhysicalSevenActuators.physicalSpace
  exact (PhysicalTranslatedControl.space_span z (PhysicalSevenActuators.actuator ha hR)).symm

theorem nine_space_eq (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    physicalSpan (nine z ha hR) =
      PhysicalTranslatedControl.space z (PhysicalNineActuators.physicalSpace ha hR) := by
  unfold nine physicalSpan PhysicalNineActuators.physicalSpace
  exact (PhysicalTranslatedControl.space_span z (PhysicalNineActuators.actuator ha hR)).symm

/-- Finite dimensionality of the literal physical span of any fixed finite
family; no realization or completion is used in this assertion. -/
theorem physicalSpan_finiteDimensional {N : ℕ} (g : Fin N → SmoothField) :
    FiniteDimensional ℝ (physicalSpan g) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range g)

theorem physicalSpan_finrank_le {N : ℕ} (g : Fin N → SmoothField) :
    Module.finrank ℝ (physicalSpan g) ≤ N := by
  classical
  apply (finrank_span_le_card (Set.range g)).trans
  simpa only [Set.toFinset_card, Fintype.card_fin] using Fintype.card_range_le g

theorem seven_finiteDimensional (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    FiniteDimensional ℝ (physicalSpan (seven z ha hR)) :=
  physicalSpan_finiteDimensional _

theorem nine_finiteDimensional (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    FiniteDimensional ℝ (physicalSpan (nine z ha hR)) :=
  physicalSpan_finiteDimensional _

theorem seven_finrank_le (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Module.finrank ℝ (physicalSpan (seven z ha hR)) ≤ 7 := physicalSpan_finrank_le _

theorem nine_finrank_le (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Module.finrank ℝ (physicalSpan (nine z ha hR)) ≤ 9 := physicalSpan_finrank_le _

theorem seven_mem (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    seven z ha hR i ∈ physicalSpan (seven z ha hR) := Submodule.subset_span ⟨i, rfl⟩

theorem nine_mem (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 9) :
    nine z ha hR i ∈ physicalSpan (nine z ha hR) := Submodule.subset_span ⟨i, rfl⟩

theorem seven_span_vanishes_outside (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (f : SmoothField) (hf : f ∈ physicalSpan (seven z ha hR))
    (p : Plane) (hp : toTorus p ∉ ControlRegionGeometry.localizationSet z a) :
    (f : Plane → Plane) p = 0 := by
  rw [seven_space_eq] at hf
  exact PhysicalTranslatedControl.space_vanishes_outside z _ _
    (PhysicalSevenActuators.physicalSpace_vanishes_outside ha hR hRa) f hf p
    (fun h => hp ((ControlRegionGeometry.mem_localizationSet_iff z a p).mpr h))

theorem nine_span_vanishes_outside (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (f : SmoothField) (hf : f ∈ physicalSpan (nine z ha hR))
    (p : Plane) (hp : toTorus p ∉ ControlRegionGeometry.localizationSet z a) :
    (f : Plane → Plane) p = 0 := by
  rw [nine_space_eq] at hf
  exact PhysicalTranslatedControl.space_vanishes_outside z _ _
    (PhysicalNineActuators.physicalSpace_vanishes_outside ha hR hRa) f hf p
    (fun h => hp ((ControlRegionGeometry.mem_localizationSet_iff z a p).mpr h))

theorem seven_span_quotient_tsupport (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (f : SmoothField) (hf : f ∈ physicalSpan (seven z ha hR)) :
    tsupport (quotient f (smooth f) (periodic f)) ⊆
      ControlRegionGeometry.localizationSet z a := by
  apply closure_minimal _ (ControlRegionGeometry.localizationSet_closed z a)
  intro q hq
  by_contra hn
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  exact hq (seven_span_vanishes_outside z ha hR hRa f hf p hn)

theorem nine_span_quotient_tsupport (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (f : SmoothField) (hf : f ∈ physicalSpan (nine z ha hR)) :
    tsupport (quotient f (smooth f) (periodic f)) ⊆
      ControlRegionGeometry.localizationSet z a := by
  apply closure_minimal _ (ControlRegionGeometry.localizationSet_closed z a)
  intro q hq
  by_contra hn
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  exact hq (nine_span_vanishes_outside z ha hR hRa f hf p hn)

theorem seven_quotient_tsupport (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (i : Fin 7) :
    tsupport (quotient (seven z ha hR i) (smooth _) (periodic _)) ⊆
      ControlRegionGeometry.localizationSet z a :=
  seven_span_quotient_tsupport z ha hR hRa _ (seven_mem z ha hR i)

theorem nine_quotient_tsupport (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hRa : R ≤ 6 * a) (i : Fin 9) :
    tsupport (quotient (nine z ha hR i) (smooth _) (periodic _)) ⊆
      ControlRegionGeometry.localizationSet z a :=
  nine_span_quotient_tsupport z ha hR hRa _ (nine_mem z ha hR i)

/-- The zero-mean property is invariant for the entire physical span of
the fixed seven translated profiles, before any Leray projection. -/
theorem seven_span_mean_zero (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (f : SmoothField) (hf : f ∈ physicalSpan (seven z ha hR)) :
    physicalMean (f : Plane → Plane) = 0 := by
  rw [seven_space_eq] at hf
  exact PhysicalTranslatedControl.space_mean_zero z _
    (PhysicalSevenActuators.physicalSpace_mean_zero ha hR) f hf

theorem seven_mean_zero (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (i : Fin 7) :
    physicalMean (seven z ha hR i : Plane → Plane) = 0 :=
  seven_span_mean_zero z ha hR _ (seven_mem z ha hR i)

theorem seven_divergence (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (i : Fin 7) (p : Plane) :
    PhysicalStress.divergence (seven z ha hR i : Plane → Plane) p = 0 := by
  rw [seven, PhysicalTranslation.translate_divergence]
  exact PhysicalSevenActuators.actuator_divergence ha hR i (p - z)

theorem seven_span_divergence (z : Plane) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (f : SmoothField) (hf : f ∈ physicalSpan (seven z ha hR)) (p : Plane) :
    PhysicalStress.divergence (f : Plane → Plane) p = 0 := by
  rw [seven_space_eq] at hf
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
  rw [PhysicalTranslation.translate_divergence]
  exact PhysicalSevenActuators.physicalSpace_le_solenoidal ha hR hg (p - z)

end FlowAnalysis.TranslatedActuatorProfiles
