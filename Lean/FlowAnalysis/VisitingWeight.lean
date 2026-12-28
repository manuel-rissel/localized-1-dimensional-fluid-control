module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.VisitingLoops

@[expose] public section

/-!
# Positive visiting weights from finite visiting intervals

The weight in this module is the actual real interval integral
`∫ t in 0..1, θ t * χ (trajectory t x)`.  Its continuity is proved by dominated
convergence, with the dominating constant obtained from compactness of the
time interval times the label space.  Positivity is proved from a genuine
positive value of a nonnegative continuous integrand, and compactness then
gives one strictly positive lower bound valid for all labels.

The last theorem uses the finite words and open visiting cover constructed
in `VisitingLoops.lean`.  An explicitly stated realization of each word on
a nonempty idle interval supplies the visiting property.  We do not assume
positivity, continuity, or a uniform lower bound for the resulting integral.
The construction of smooth time coefficients and of the ODE flow realizing
the words remains outside this module.
-/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace FlowAnalysis.VisitingWeight

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual visiting integral for a separated time and spatial cutoff. -/
noncomputable def weight (trajectory : ℝ → X → Y) (θ : ℝ → ℝ) (χ : Y → ℝ) (x : X) : ℝ :=
  ∫ t in (0 : ℝ)..1, θ t * χ (trajectory t x)

/-- Joint continuity on compact labels supplies the uniform domination
needed for continuity of a parameter-dependent interval integral. -/
theorem continuous_integral_on_compact_labels [CompactSpace X] [FirstCountableTopology X]
    (f : ℝ × X → ℝ) (hf : Continuous f) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, f (t, x)) := by
  obtain ⟨C, hC⟩ := ((isCompact_uIcc : IsCompact (uIcc a b)).prod
    (isCompact_univ : IsCompact (univ : Set X))).exists_bound_of_continuousOn hf.continuousOn
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => C)
  · intro x
    exact (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun t ht => hC (t, x) ⟨uIoc_subset_uIcc ht, mem_univ x⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t _ =>
      hf.comp (continuous_const.prodMk continuous_id)

/-- Continuity of the genuine weight; no regularity of the integral is an input. -/
theorem continuous_weight [CompactSpace X] [FirstCountableTopology X]
    (trajectory : ℝ → X → Y) (θ : ℝ → ℝ) (χ : Y → ℝ)
    (htrajectory : Continuous (fun p : ℝ × X => trajectory p.1 p.2))
    (hθ : Continuous θ) (hχ : Continuous χ) :
    Continuous (weight trajectory θ χ) := by
  exact continuous_integral_on_compact_labels
    (fun p => θ p.1 * χ (trajectory p.1 p.2))
    ((hθ.comp continuous_fst).mul (hχ.comp htrajectory)) 0 1

/-- A single interior positive value already suffices, since continuity
provides a positive interval around it. -/
theorem weight_pos_of_visit (trajectory : ℝ → X → Y) (θ : ℝ → ℝ) (χ : Y → ℝ)
    (htrajectory : Continuous (fun p : ℝ × X => trajectory p.1 p.2))
    (hθ : Continuous θ) (hχ : Continuous χ)
    (hθnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t) (hχnonneg : ∀ y, 0 ≤ χ y)
    (x : X) (hvisit : ∃ t ∈ Ioo (0 : ℝ) 1, 0 < θ t ∧ χ (trajectory t x) = 1) :
    0 < weight trajectory θ χ x := by
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · exact (hθ.mul (hχ.comp (htrajectory.comp
      (continuous_id.prodMk continuous_const)))).continuousOn
  · intro t ht
    exact mul_nonneg (hθnonneg t ⟨ht.1.le, ht.2⟩) (hχnonneg _)
  · obtain ⟨t, ht, hpositive, hone⟩ := hvisit
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, by rw [hone, mul_one]; exact hpositive⟩

/-- On compact labels the positive continuous integral has a strictly positive
minimum.  The empty label space is handled without an artificial inhabitant. -/
theorem exists_uniform_positive_weight [CompactSpace X] [FirstCountableTopology X]
    (trajectory : ℝ → X → Y) (θ : ℝ → ℝ) (χ : Y → ℝ)
    (htrajectory : Continuous (fun p : ℝ × X => trajectory p.1 p.2))
    (hθ : Continuous θ) (hχ : Continuous χ)
    (hθnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t) (hχnonneg : ∀ y, 0 ≤ χ y)
    (hvisit : ∀ x, ∃ t ∈ Ioo (0 : ℝ) 1, 0 < θ t ∧ χ (trajectory t x) = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ weight trajectory θ χ x := by
  by_cases hne : (univ : Set X).Nonempty
  · obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn hne
      (continuous_weight trajectory θ χ htrajectory hθ hχ).continuousOn
    refine ⟨weight trajectory θ χ x,
      weight_pos_of_visit trajectory θ χ htrajectory hθ hχ hθnonneg hχnonneg x (hvisit x), ?_⟩
    exact fun y => hmin (mem_univ y)
  · refine ⟨1, by norm_num, fun x => ?_⟩
    exact (hne ⟨x, mem_univ x⟩).elim

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The denominator in the characteristic construction is genuinely nonzero. -/
theorem weight_ne_zero_of_uniform_bound (trajectory : ℝ → X → Y)
    (θ : ℝ → ℝ) (χ : Y → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hbound : ∀ x, δ ≤ weight trajectory θ χ x) (x : X) :
    weight trajectory θ χ x ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le hδ (hbound x))

/-- Continuity of the reciprocal follows from the actual strictly positive
integral and is useful for the characteristic control formula. -/
theorem continuous_inverse_weight [CompactSpace X] [FirstCountableTopology X]
    (trajectory : ℝ → X → Y) (θ : ℝ → ℝ) (χ : Y → ℝ)
    (htrajectory : Continuous (fun p : ℝ × X => trajectory p.1 p.2))
    (hθ : Continuous θ) (hχ : Continuous χ) {δ : ℝ}
    (hδ : 0 < δ) (hbound : ∀ x, δ ≤ weight trajectory θ χ x) :
    Continuous (fun x => (weight trajectory θ χ x)⁻¹) := by
  exact (continuous_weight trajectory θ χ htrajectory hθ hχ).inv₀
    (weight_ne_zero_of_uniform_bound trajectory θ χ hδ hbound)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The same lower bound gives a concrete upper bound on the reciprocal. -/
theorem inverse_weight_le (trajectory : ℝ → X → Y)
    (θ : ℝ → ℝ) (χ : Y → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hbound : ∀ x, δ ≤ weight trajectory θ χ x) (x : X) :
    (weight trajectory θ χ x)⁻¹ ≤ δ⁻¹ :=
  inv_anti₀ hδ (hbound x)

open VisitingLoops

/-- A finite visiting cover and actual idle intervals imply the per-label
visiting condition.  The midpoint calculation verifies that the selected
time lies strictly inside the global time interval. -/
theorem visits_of_word_intervals (g : I → X ≃ₜ X)
    (words : Finset (List (Letter I))) (O : Set X)
    (hcover : ∀ x, ∃ w ∈ words, wordHomeomorph g w x ∈ O)
    (trajectory : ℝ → X → X) (θ : ℝ → ℝ) (χ : X → ℝ)
    (hχone : ∀ x ∈ O, χ x = 1)
    (left right : List (Letter I) → ℝ)
    (hinterval : ∀ w ∈ words, 0 ≤ left w ∧ left w < right w ∧ right w ≤ 1)
    (hidle : ∀ w ∈ words, ∀ t ∈ Ioo (left w) (right w),
      ∀ x, trajectory t x = wordHomeomorph g w x)
    (hpositive : ∀ w ∈ words, ∀ t ∈ Ioo (left w) (right w), 0 < θ t) :
    ∀ x, ∃ t ∈ Ioo (0 : ℝ) 1, 0 < θ t ∧ χ (trajectory t x) = 1 := by
  intro x
  obtain ⟨w, hw, hx⟩ := hcover x
  obtain ⟨hl, hlr, hr⟩ := hinterval w hw
  have hmiddle : (left w + right w) / 2 ∈ Ioo (left w) (right w) := by
    constructor <;> linarith
  refine ⟨(left w + right w) / 2, ⟨by linarith, by linarith⟩,
    hpositive w hw _ hmiddle, ?_⟩
  rw [hidle w hw _ hmiddle]
  exact hχone _ hx

/-- The final analytic part of the visiting construction, using actual
finite words and explicitly realized positive-length visiting intervals. -/
theorem uniform_weight_of_word_intervals [CompactSpace X] [FirstCountableTopology X]
    (g : I → X ≃ₜ X) (words : Finset (List (Letter I))) (O : Set X)
    (hcover : ∀ x, ∃ w ∈ words, wordHomeomorph g w x ∈ O)
    (trajectory : ℝ → X → X) (θ : ℝ → ℝ) (χ : X → ℝ)
    (htrajectory : Continuous (fun p : ℝ × X => trajectory p.1 p.2))
    (hθ : Continuous θ) (hχ : Continuous χ)
    (hθnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t) (hχnonneg : ∀ x, 0 ≤ χ x)
    (hχone : ∀ x ∈ O, χ x = 1)
    (left right : List (Letter I) → ℝ)
    (hinterval : ∀ w ∈ words, 0 ≤ left w ∧ left w < right w ∧ right w ≤ 1)
    (hidle : ∀ w ∈ words, ∀ t ∈ Ioo (left w) (right w),
      ∀ x, trajectory t x = wordHomeomorph g w x)
    (hpositive : ∀ w ∈ words, ∀ t ∈ Ioo (left w) (right w), 0 < θ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ weight trajectory θ χ x := by
  exact exists_uniform_positive_weight trajectory θ χ htrajectory hθ hχ hθnonneg hχnonneg
    (visits_of_word_intervals g words O hcover trajectory θ χ hχone
      left right hinterval hidle hpositive)

end FlowAnalysis.VisitingWeight
