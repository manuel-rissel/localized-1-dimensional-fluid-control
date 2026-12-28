module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalPointSpanning
public import FlowAnalysis.GlobalBackgroundForces

@[expose] public section

/-!
# Local pointwise spanning by genuine localized torus fields

The compact planar stream-field construction is descended by its actual
periodization.  The resulting canonical smooth quotient representative has
support in the compact image of the planar support, has zero genuine Haar
mean in every natural Sobolev order, and is fixed by the full Leray map.
Thus every real vector is attained at every interior point of the control
region by a member of the actual localized projected-field class.

Point evaluation always uses the canonical smooth representative, never an
arbitrary representative of an L2 equivalence class.  The result here is
the inside-control-region case; it makes no claim about exterior points.
-/

noncomputable section

namespace FlowAnalysis.LocalPointSpanningTorus

open Set PhysicalStress Periodization PeriodicVortices LocalTorusForcing
open TorusFourier TorusSobolev TorusSmooth SobolevLens CoreTransportSobolev
open ActuatorMean ActuatorLocalization TorusSolenoidal LocalPointSpanning

abbrev Plane := ℝ × ℝ

/-- The actual real point value of the canonical smooth quotient field. -/
def quotientValue (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (q : Torus) : Plane :=
  (((ofPeriodicPlanar u hu hp 0).val q).re,
    ((ofPeriodicPlanar u hu hp 1).val q).re)

theorem quotientValue_toTorus (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) (p : Plane) :
    quotientValue u hu hp (toTorus p) = u p := rfl

theorem quotientValue_continuous (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p) : Continuous (quotientValue u hu hp) :=
  (Complex.continuous_re.comp (ofPeriodicPlanar u hu hp 0).val.continuous).prodMk
    (Complex.continuous_re.comp (ofPeriodicPlanar u hu hp 1).val.continuous)

/-- Genuine periodization vanishes outside the quotient image of the
compact antecedent's support.  Compactness supplies the closedness needed
for topological support, including its boundary. -/
theorem periodizeVector_quotient_tsupport_subset (f : Plane → Plane)
    (hc : HasCompactSupport f)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (periodizeVector 1 f)) :
    tsupport (vectorContinuous (ofPeriodicPlanar (periodizeVector 1 f) hu
      (periodizeVector_shift 1 f))) ⊆ toTorus '' tsupport f := by
  apply closure_minimal _ (hc.image toTorus_continuous).isClosed
  intro q hq
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  by_contra hn
  have hz := periodizeVector_eq_zero_of_notMem_image f (tsupport f) subset_rfl p hn
  apply hq
  apply PiLp.ext
  intro j
  fin_cases j
  · change ((periodizeVector 1 f p).1 : ℂ) = 0
    rw [hz]
    rfl
  · change ((periodizeVector 1 f p).2 : ℂ) = 0
    rw [hz]
    rfl

/-- At a point of an open planar control set the actual compact
construction provides a genuine quotient profile, with a compact support
set contained in the image of that open set. -/
theorem exists_localized_projected_value (m : ℕ) {O : Set Plane} (hO : IsOpen O)
    {x : Plane} (hx : x ∈ O) (v : Plane) :
    ∃ (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
      (hp : ∀ p n, u (p + shift 1 n) = u p) (K : Set Torus),
      IsCompact K ∧ K ⊆ toTorus '' O ∧
      tsupport (vectorContinuous (ofPeriodicPlanar u hu hp)) ⊆ K ∧
      (∀ p, divergence u p = 0) ∧
      mean (planarSobolev m u hu hp).1 = 0 ∧
      projection (m : ℝ) (planarSobolev m u hu hp) = planarSobolev m u hu hp ∧
      quotientValue u hu hp (toTorus x) = v := by
  obtain ⟨f, hf, hc, hs, hd, _, _, hv, hu, hdu⟩ :=
    exists_compact_solenoidal_periodized_value hO hx v
  refine ⟨periodizeVector 1 f, hu, periodizeVector_shift 1 f,
    toTorus '' tsupport f, hc.image toTorus_continuous, image_mono hs,
    periodizeVector_quotient_tsupport_subset f hc hu, hdu, ?_, ?_, ?_⟩
  · exact planarSobolev_mean_zero_of_compact_solenoidal_periodize m
      (periodizeVector 1 f) f hu (periodizeVector_shift 1 f) hf hc hd rfl
  · exact projection_ofPeriodicPlanar_of_divergence_zero m
      (periodizeVector 1 f) hu (periodizeVector_shift 1 f) hdu
  · exact hv

/-- Values of actual smooth real localized, zero-mean profiles fixed by
the full Leray projection.  These form a subclass of the construction's
projected localized profiles because the projected field equals the input. -/
def projectedValues (m : ℕ) (ω : Set Torus) (q : Torus) : Set Plane :=
  {v | ∃ (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + shift 1 n) = u p),
    tsupport (vectorContinuous (ofPeriodicPlanar u hu hp)) ⊆ ω ∧
    mean (planarSobolev m u hu hp).1 = 0 ∧
    projection (m : ℝ) (planarSobolev m u hu hp) = planarSobolev m u hu hp ∧
    quotientValue u hu hp q = v}

/-- Every vector is attained at any point of an arbitrary open quotient
control region; no separate injective-chart assumption is needed. -/
theorem mem_projectedValues_of_mem_open (m : ℕ) {ω : Set Torus} (hω : IsOpen ω)
    {q : Torus} (hq : q ∈ ω) (v : Plane) : v ∈ projectedValues m ω q := by
  obtain ⟨x, rfl⟩ := toTorus_surjective q
  obtain ⟨u, hu, hp, K, _, hK, hs, _, hm, hP, hv⟩ :=
    exists_localized_projected_value m (hω.preimage toTorus_continuous) hq v
  refine ⟨u, hu, hp, hs.trans (hK.trans ?_), hm, hP, hv⟩
  exact image_preimage_subset toTorus ω

theorem projectedValues_eq_univ (m : ℕ) {ω : Set Torus} (hω : IsOpen ω)
    {q : Torus} (hq : q ∈ ω) : projectedValues m ω q = univ :=
  eq_univ_iff_forall.mpr (mem_projectedValues_of_mem_open m hω hq)

/-- Concrete pointwise spanning at interior points follows from the
actual local profiles, in every natural Sobolev order. -/
theorem span_projectedValues_eq_top (m : ℕ) {ω : Set Torus} (hω : IsOpen ω)
    {q : Torus} (hq : q ∈ ω) : Submodule.span ℝ (projectedValues m ω q) = ⊤ := by
  rw [projectedValues_eq_univ m hω hq, Submodule.span_univ]

end FlowAnalysis.LocalPointSpanningTorus
