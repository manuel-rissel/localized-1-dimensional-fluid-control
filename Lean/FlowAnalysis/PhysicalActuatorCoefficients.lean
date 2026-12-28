module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalControlWords
public import FlowAnalysis.PhysicalSevenActuators
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Bounded measurable coefficients in the original physical actuators

Membership of a force in a finite physical span is turned into actual scalar
control functions. The synthesis map into the genuine Sobolev realization
has finite-dimensional range. Its surjectivity onto that range supplies a
linear right inverse, which is continuous because its domain is finite
dimensional. Thus one fixed choice of coordinates preserves measurability,
boundedness and continuity at every nonswitching time. No linear independence
of the original profiles and no coefficient-selection hypothesis is needed.

Injectivity of the actual smooth-field realization gives literal physical
reconstruction, before applying the Leray projector.
-/

noncomputable section

namespace FlowAnalysis.PhysicalActuatorCoefficients

open Set Filter MeasureTheory RealSmoothSobolev TorusSobolev PhysicalControlWords
open scoped Topology

variable {N : ℕ}

/-- The original physical actuator span. -/
def physicalSpan (g : Fin N → SmoothField) : Submodule ℝ SmoothField :=
  Submodule.span ℝ (Set.range g)

/-- Synthesis of real coefficients in the genuine Sobolev realization. -/
def synthesis (m : ℕ) (g : Fin N → SmoothField) :
    (Fin N → ℝ) →ₗ[ℝ] Sobolev (m : ℝ) :=
  Fintype.linearCombination ℝ (fun i => realize m (g i))

@[simp] theorem synthesis_apply (m : ℕ) (g : Fin N → SmoothField) (c : Fin N → ℝ) :
    synthesis m g c = ∑ i, c i • realize m (g i) := rfl

/-- The actual finite-dimensional range, with its inherited Sobolev norm. -/
def realizedSpan (m : ℕ) (g : Fin N → SmoothField) : Submodule ℝ (Sobolev (m : ℝ)) :=
  LinearMap.range (synthesis m g)

instance realizedSpan_finiteDimensional (m : ℕ) (g : Fin N → SmoothField) :
    FiniteDimensional ℝ (realizedSpan m g) :=
  (synthesis m g).finiteDimensional_range

theorem realize_mem (m : ℕ) (g : Fin N → SmoothField) (f : SmoothField)
    (hf : f ∈ physicalSpan g) : realize m f ∈ realizedSpan m g := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  refine ⟨c, ?_⟩
  rw [← hc, map_sum]
  simp only [synthesis_apply, map_smul]

/-- Synthesis viewed as a continuous surjection onto its actual range. -/
def rangeSynthesis (m : ℕ) (g : Fin N → SmoothField) :
    (Fin N → ℝ) →L[ℝ] realizedSpan m g :=
  (synthesis m g).rangeRestrict.toContinuousLinearMap

theorem rangeSynthesis_surjective (m : ℕ) (g : Fin N → SmoothField) :
    Function.Surjective (rangeSynthesis m g) :=
  (synthesis m g).surjective_rangeRestrict

/-- Existence is proved from finite-dimensional linear algebra; this is
not an extra selection or coordinate hypothesis on the actuator family. -/
theorem exists_rightInverse (m : ℕ) (g : Fin N → SmoothField) :
    ∃ R : realizedSpan m g →L[ℝ] (Fin N → ℝ),
      (rangeSynthesis m g).comp R = ContinuousLinearMap.id ℝ (realizedSpan m g) :=
  (rangeSynthesis m g).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (rangeSynthesis_surjective m g))

/-- A fixed continuous linear coefficient selector for the original family.
The selector need not be unique when the family is linearly dependent. -/
def rightInverse (m : ℕ) (g : Fin N → SmoothField) :
    realizedSpan m g →L[ℝ] (Fin N → ℝ) := (exists_rightInverse m g).choose

theorem rightInverse_spec (m : ℕ) (g : Fin N → SmoothField) (v : realizedSpan m g) :
    rangeSynthesis m g (rightInverse m g v) = v :=
  congrArg (fun L : realizedSpan m g →L[ℝ] realizedSpan m g => L v)
    (exists_rightInverse m g).choose_spec

/-- The realized force regarded as a function into its actual finite span. -/
def realizedForce (m : ℕ) (g : Fin N → SmoothField) (f : ℝ → SmoothField)
    (hf : ∀ t, f t ∈ physicalSpan g) (t : ℝ) : realizedSpan m g :=
  ⟨realize m (f t), realize_mem m g (f t) (hf t)⟩

/-- Actual scalar coefficient functions, with a single fixed linear choice
at every time. -/
def coefficients (m : ℕ) (g : Fin N → SmoothField) (f : ℝ → SmoothField)
    (hf : ∀ t, f t ∈ physicalSpan g) (t : ℝ) : Fin N → ℝ :=
  rightInverse m g (realizedForce m g f hf t)

theorem coefficients_reconstruct (m : ℕ) (g : Fin N → SmoothField)
    (f : ℝ → SmoothField) (hf : ∀ t, f t ∈ physicalSpan g) (t : ℝ) :
    ∑ i, coefficients m g f hf t i • g i = f t := by
  apply realize_injective m
  have h := congrArg Subtype.val (rightInverse_spec m g (realizedForce m g f hf t))
  change synthesis m g (coefficients m g f hf t) = realize m (f t) at h
  rw [map_sum]
  simpa only [synthesis_apply, map_smul] using h

theorem realizedForce_stronglyMeasurable (m : ℕ) (g : Fin N → SmoothField)
    (f : ℝ → SmoothField) (hf : ∀ t, f t ∈ physicalSpan g)
    (hmeas : StronglyMeasurable (fun t => realize m (f t))) :
    StronglyMeasurable (realizedForce m g f hf) :=
  (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp hmeas

theorem coefficients_stronglyMeasurable (m : ℕ) (g : Fin N → SmoothField)
    (f : ℝ → SmoothField) (hf : ∀ t, f t ∈ physicalSpan g)
    (hmeas : StronglyMeasurable (fun t => realize m (f t))) :
    StronglyMeasurable (coefficients m g f hf) :=
  (rightInverse m g).continuous.comp_stronglyMeasurable
    (realizedForce_stronglyMeasurable m g f hf hmeas)

theorem coefficients_continuousAt (m : ℕ) (g : Fin N → SmoothField)
    (f : ℝ → SmoothField) (hf : ∀ t, f t ∈ physicalSpan g) (t : ℝ)
    (hcont : ContinuousAt (fun r => realize m (f r)) t) :
    ContinuousAt (coefficients m g f hf) t :=
  (rightInverse m g).continuous.continuousAt.comp (hcont.codRestrict _)

/-- A quantitative bound with one fixed operator norm, independent of time
and of the force being represented. -/
theorem coefficients_norm_le (m : ℕ) (g : Fin N → SmoothField)
    (f : ℝ → SmoothField) (hf : ∀ t, f t ∈ physicalSpan g) (t : ℝ) :
    ‖coefficients m g f hf t‖ ≤ ‖rightInverse m g‖ * ‖realize m (f t)‖ :=
  (rightInverse m g).le_opNorm (realizedForce m g f hf t)

theorem coefficients_bounded (m : ℕ) (g : Fin N → SmoothField)
    (f : ℝ → SmoothField) (hf : ∀ t, f t ∈ physicalSpan g)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖realize m (f t)‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖coefficients m g f hf t‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := hb
  have hR : 0 ≤ ‖rightInverse m g‖ := norm_nonneg (rightInverse m g)
  refine ⟨‖rightInverse m g‖ * C, mul_nonneg hR hC, ?_⟩
  intro t
  exact (coefficients_norm_le m g f hf t).trans
    (mul_le_mul_of_nonneg_left (hb t) hR)

theorem coefficient_memLp_top (m : ℕ) (g : Fin N → SmoothField)
    (f : ℝ → SmoothField) (hf : ∀ t, f t ∈ physicalSpan g)
    (hmeas : StronglyMeasurable (fun t => realize m (f t)))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖realize m (f t)‖ ≤ C)
    (T : ℝ) (i : Fin N) :
    MemLp (fun t => coefficients m g f hf t i) ⊤ (volume.restrict (Icc 0 T)) := by
  have hm := (continuous_apply i).comp_stronglyMeasurable
    (coefficients_stronglyMeasurable m g f hf hmeas)
  obtain ⟨B, _, hB⟩ := coefficients_bounded m g f hf hb
  apply memLp_top_of_bound hm.aestronglyMeasurable B
  exact Filter.Eventually.of_forall (fun t => (norm_le_pi_norm _ i).trans (hB t))

/-- Literal bounded measurable scalar controls, continuous away from the
given finite switching set and belonging individually to L-infinity. -/
def IsAdmissible (T : ℝ) (switches : Finset ℝ) (c : ℝ → Fin N → ℝ) : Prop :=
  StronglyMeasurable c ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ t i, |c t i| ≤ B) ∧
  (∀ t, t ∉ switches → ContinuousAt c t) ∧
  (∀ i, MemLp (fun t => c t i) ⊤ (volume.restrict (Icc 0 T)))

/-- Every literal finite-word trajectory has one actual bounded measurable
coefficient function for each original physical generator. -/
theorem trajectory_exists_coefficients (m : ℕ) (g : Fin N → SmoothField)
    {ν T : ℝ} {x y : Sobolev (m : ℝ)}
    (a : Trajectory m ν (physicalSpan g) T x y) :
    ∃ c : ℝ → Fin N → ℝ, IsAdmissible T a.switches c ∧
      ∀ t, a.force t = ∑ i, c t i • g i := by
  refine ⟨coefficients m g a.force a.force_mem, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact coefficients_stronglyMeasurable m g a.force a.force_mem a.force_measurable
  · obtain ⟨B, hB, hb⟩ := coefficients_bounded m g a.force a.force_mem a.force_bounded
    refine ⟨B, hB, fun t i => ?_⟩
    exact (norm_le_pi_norm _ i).trans (hb t)
  · intro t ht
    exact coefficients_continuousAt m g a.force a.force_mem t (a.force_continuous t ht)
  · exact coefficient_memLp_top m g a.force a.force_mem a.force_measurable a.force_bounded T
  · intro t
    exact (coefficients_reconstruct m g a.force a.force_mem t).symm

/-- In particular, a trajectory in the actual seven-profile span admits
seven bounded measurable scalar controls multiplying those same profiles. -/
theorem seven_trajectory_exists_coefficients (m : ℕ) {ν T a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) {x y : Sobolev (m : ℝ)}
    (w : Trajectory m ν (PhysicalSevenActuators.physicalSpace ha hR) T x y) :
    ∃ c : ℝ → Fin 7 → ℝ, IsAdmissible T w.switches c ∧
      ∀ t, w.force t = ∑ i, c t i • PhysicalSevenActuators.actuator ha hR i :=
  trajectory_exists_coefficients m (PhysicalSevenActuators.actuator ha hR) w

/-- Actual finite-arc reachability yields a literal controlled trajectory
and its bounded measurable coefficients in the original physical family. -/
theorem reaches_exists_trajectory_coefficients (m : ℕ) (g : Fin N → SmoothField)
    {ν T : ℝ} {x y : Sobolev (m : ℝ)}
    (h : PhysicalControlReachability.Reaches m ν (physicalSpan g) T x y)
    (hx : x ∈ PhysicalPhaseSpace.smoothStates m) :
    ∃ a : Trajectory m ν (physicalSpan g) T x y,
      ∃ c : ℝ → Fin N → ℝ, IsAdmissible T a.switches c ∧
        ∀ t, a.force t = ∑ i, c t i • g i := by
  obtain ⟨a⟩ := PhysicalControlWords.exists_trajectory h hx
  obtain ⟨c, hc, hrec⟩ := trajectory_exists_coefficients m g a
  exact ⟨a, c, hc, hrec⟩

/-- A concrete seven-control realization of every direction in the checked
initial quadratic extension. Time, literal physical state, physical force,
bounded measurable scalar coefficients and endpoint approximation are all
provided. The hypotheses left are the separately standard solution
data and continuity and identification of the free endpoint map. -/
theorem extended_direction_seven_control_realization {ν : ℝ}
    (C : DirectPhysicalAvailability.ConstantForceData ν) (m : ℕ) (hν : 0 ≤ ν)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hsmall : 10 * a < 1)
    (Φ : ℝ → Sobolev (m : ℝ) → Sobolev (m : ℝ))
    (hΦ : SmoothFreeEvolution.EndpointCompatible C.toFreeData m Φ)
    (hcontinuous : ∀ t : ℝ, 0 < t → Continuous (Φ t))
    (h : Sobolev (m : ℝ)) (hh : h ∈ FiniteActuators.extendedSpace m ha hR)
    (v : SmoothField)
    (hv : ∀ p, PhysicalStress.divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0)
    (α ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ T : ℝ, 0 < T ∧ T < τ ∧ ∃ y : Sobolev (m : ℝ),
      ∃ w : Trajectory m ν (PhysicalSevenActuators.physicalSpace ha hR)
          T (realize m v) y,
        ∃ c : ℝ → Fin 7 → ℝ, IsAdmissible T w.switches c ∧
          (∀ t, w.force t = ∑ i, c t i • PhysicalSevenActuators.actuator ha hR i) ∧
          ‖y - (realize m v + α • h)‖ < ε := by
  have hav := PhysicalSevenActuators.extendedSpace_le_available C m hν ha hR hsmall
    Φ hΦ hcontinuous hh
  have hvs : realize m v ∈ PhysicalPhaseSpace.smoothStates m := ⟨v, hv, rfl⟩
  obtain ⟨T, hT, hTτ, y, hreach, hclose⟩ := hav (realize m v) hvs α ε hε τ hτ
  obtain ⟨w⟩ := PhysicalControlWords.exists_trajectory hreach hvs
  obtain ⟨c, hc, hrec⟩ := seven_trajectory_exists_coefficients m ha hR w
  exact ⟨T, hT, hTτ, y, w, c, hc, hrec, hclose⟩

end FlowAnalysis.PhysicalActuatorCoefficients
