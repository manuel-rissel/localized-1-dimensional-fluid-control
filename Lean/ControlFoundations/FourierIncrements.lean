module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.FamilyPhysical
public import ControlFoundations.PhysicalMatching
public import ControlFoundations.Localized

/-!
# Reduction of the projection problem to finite Fourier increments

The directions to test have finite Fourier support. They are increments
of the velocity, not additional forcing profiles. Each approximating
family must use the original two spatial profiles. The argument below
uses a common time interval and uniform approximation of continuous
families of terminal states.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.FamilyPhysical

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalControlReachability PhysicalControlMomentum PhysicalObservations
open RealSobolevDensity Families PhysicalActuatorCoefficients

attribute [local irreducible] TorusSobolev.HasOrder

/-- Smooth zero-mean solenoidal trigonometric polynomials. -/
def polynomials (m : ℕ) : Set (strong m) :=
  {d | ∃ S : Finset FourierLeray.Frequency,
    ∀ k ∉ S, TorusFourier.fourier d.val.val k = 0}

/-- Symmetric Fourier cutoffs preserve all three constraints. -/
theorem dense_polynomials (m : ℕ) : Dense (polynomials m) := by
  intro d
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hr : TorusReal.IsReal d.val.val := by
    obtain ⟨v,_,he⟩ := (mem_smoothStates_iff m _).mp d.property.1
    rw [← he]
    exact RealSobolevReality.realize_isReal m v
  have hp : TorusFourier.leray d.val.val = d.val.val :=
    congrArg Subtype.val (projection_eq_self_of_mem_smoothStates m d.property.1)
  obtain ⟨S,hS⟩ := ((Metric.tendsto_nhds.mp
    (smoothApproximation_tendsto m d.val hr)) ε hε).exists
  let y := realize m (smoothApproximation S d.val.val)
  have hy : y ∈ strong m := by
    refine ⟨realize_mem_smoothStates m _ (smoothApproximation_divergence S _ hr hp),?_⟩
    change momentum m y = 0
    exact (mean_smoothApproximation m S _ hr).trans d.property.2
  refine ⟨⟨y,hy⟩,⟨symmetricSet S,?_⟩,?_⟩
  · intro k hk
    change TorusFourier.fourier (realize m (smoothApproximation S d.val.val)).val k = 0
    rw [realize_smoothApproximation m S _ hr]
    exact (truncateL2_fourier (symmetricSet S) d.val.val k).trans (ite_eq_right hk)
  · exact (dist_comm _ _).trans_lt hS

variable {ν : ℝ} {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The only short-time shifts required here are those of trigonometric
polynomials with continuously varying real amplitudes. -/
def FourierDirections (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hν : 0 < ν) (m : ℕ) (F : Submodule ℝ SmoothField) (T : ℝ) : Prop :=
  ∀ d ∈ polynomials m, ∀ U : C(K,smoothStates m), ∀ a : C(K,ℝ),
    (evolution K hν m F T).Relates U (U + a • ContinuousMap.const K (direction m d))

theorem scalar_of_fourier [T2Space K] {hν : 0 < ν} {m : ℕ}
    {F : Submodule ℝ SmoothField} {T : ℝ} (hf : FourierDirections K hν m F T) :
    ScalarDirections K hν m F T := by
  intro d U a
  let e := evolution K hν m F T
  have hid : ∀ Y, e.Relates Y Y := by
    have hz : (0 : strong m) ∈ polynomials m := by
      refine ⟨∅, fun k _ => ?_⟩
      change TorusFourier.fourier 0 k = 0
      rw [map_zero]
      rfl
    intro Y
    simpa only [zero_smul,add_zero] using hf 0 hz Y (0 : C(K,ℝ))
  have hr := relates_add_of_dense_image e hid (direction m)
    (polynomials m) (dense_polynomials m) hf U (a • ContinuousMap.const K d)
  have he : (ContinuousLinearMap.compLeftContinuous ℝ K (direction m))
      (a • ContinuousMap.const K d) = a • ContinuousMap.const K (direction m d) := by
    ext1 p
    exact map_smul (direction m) (a p) d
  rwa [he] at hr

/-- A real Fourier direction has at most one pair of opposite frequencies. -/
def OneFrequency {m : ℕ} (d : strong m) : Prop :=
  ∃ k : FourierLeray.Frequency,
    ∀ l, l ≠ k → l ≠ -k → TorusFourier.fourier d.val.val l = 0

theorem decompose_frequency {m : ℕ} (d : strong m) (k : FourierLeray.Frequency) :
    ∃ w : strong m, OneFrequency w ∧
      ∀ l, TorusFourier.fourier (d-w).val.val l =
        if l ∈ symmetricSet {k} then 0 else TorusFourier.fourier d.val.val l := by
  have hr : TorusReal.IsReal d.val.val := by
    obtain ⟨v,_,he⟩ := (mem_smoothStates_iff m _).mp d.property.1
    rw [← he]
    exact RealSobolevReality.realize_isReal m v
  have hp : TorusFourier.leray d.val.val = d.val.val :=
    congrArg Subtype.val (projection_eq_self_of_mem_smoothStates m d.property.1)
  let w := realize m (smoothApproximation {k} d.val.val)
  have hw : w ∈ strong m := by
    refine ⟨realize_mem_smoothStates m _ (smoothApproximation_divergence {k} _ hr hp),?_⟩
    change momentum m w = 0
    exact (mean_smoothApproximation m {k} _ hr).trans d.property.2
  have hw' : ∀ l, TorusFourier.fourier w.val l =
      if l ∈ symmetricSet {k} then TorusFourier.fourier d.val.val l else 0 := by
    intro l
    unfold w
    rw [realize_smoothApproximation m {k} _ hr]
    exact truncateL2_fourier _ _ _
  refine ⟨⟨w,hw⟩,⟨k,?_⟩,?_⟩
  · intro l hl hn
    change TorusFourier.fourier w.val l = 0
    rw [hw']
    by_cases h0 : l = 0
    · subst l
      rw [ite_eq_left (zero_mem_symmetricSet _), TorusFourier.fourier_zero_eq_mean]
      exact d.property.2
    · exact ite_eq_right (by simp [symmetricSet, h0, hl, hn])
  · intro l
    change TorusFourier.fourier (d.val.val - w.val) l = _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hw']
    split_ifs <;> simp

/-- It suffices to establish the compact-family shift for each real
frequency pair, independently of all other frequencies. -/
def ModeDirections (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hν : 0 < ν) (m : ℕ) (F : Submodule ℝ SmoothField) (T : ℝ) : Prop :=
  ∀ d : strong m, OneFrequency d → ∀ U : C(K,smoothStates m), ∀ a : C(K,ℝ),
    (evolution K hν m F T).Relates U (U + a • ContinuousMap.const K (direction m d))

theorem fourier_of_mode {hν : 0 < ν} {m : ℕ} {F : Submodule ℝ SmoothField} {T : ℝ}
    (hf : ModeDirections K hν m F T) : FourierDirections K hν m F T := by
  classical
  rintro d ⟨S,hS⟩
  induction S using Finset.induction_on generalizing d with
  | empty =>
    exact hf d ⟨0,fun k _ _ => hS k (Finset.notMem_empty k)⟩
  | @insert k S _ ih =>
    obtain ⟨w,hw,hw'⟩ := decompose_frequency d k
    have hs : ∀ l ∉ S, TorusFourier.fourier (d-w).val.val l = 0 := by
      intro l hl
      rw [hw']
      split_ifs with h
      · rfl
      · exact hS l (by
          rw [Finset.mem_insert]
          rintro (rfl|hl')
          · exact h (subset_symmetricSet _ (Finset.mem_singleton_self _))
          · exact hl hl')
    intro U a
    have h := (evolution K hν m F T).trans (hf w hw U a) (ih (d-w) hs _ a)
    have he : U + a • ContinuousMap.const K (direction m w) +
        a • ContinuousMap.const K (direction m (d-w)) =
        U + a • ContinuousMap.const K (direction m d) := by
      ext1 p
      change U p + a p • direction m w + a p • direction m (d-w) =
        U p + a p • direction m d
      rw [add_assoc, ← smul_add, ← map_add, add_sub_cancel]
    rwa [he] at h

set_option maxHeartbeats 600000 in
/-- Conditional projection theorem for the two translated localized
profiles. The hypothesis concerns continuous approximations to the
single-frequency shifts on the compatible observation balls. It is a
stronger requirement than pointwise approximate reachability. -/
theorem two_profile_projection (hν : 0 < ν) (m : ℕ) (z : ℝ × ℝ)
    {a : ℝ} (ha : 0 < a) (T : ℝ) (hT : 0 < T)
    (v : SmoothField) (hv : v ∈ solenoidalFields)
    (E : Submodule ℝ Registry.L2) [FiniteDimensional ℝ E]
    (hmode : ∀ r : ℝ, 0 < r → ModeDirections (closedBall (0 : (restricted E).range) r)
        hν m (physicalSpan (Localized.pair z ha)) T)
    (target : Registry.L2) (ht : Registry.Velocity target)
    (hm : Registry.mean target = Registry.mean (physical v))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : smoothStates m, ∃ w : PhysicalControlWords.Trajectory m ν
        (physicalSpan (Localized.pair z ha)) T (realize m v) y.val,
      ∃ c : ℝ → Fin 2 → ℝ, IsAdmissible T w.switches c ∧
        (∀ t, w.force t = ∑ i, c t i • Localized.pair z ha i) ∧
        (∀ t, PhysicalMean.physicalMean (w.force t) = 0) ∧
        Registry.mean (measure m y) = Registry.mean target ∧
        Registry.ordinaryL2Norm (measure m y - target) < ε ∧
        Registry.SameProjection E (measure m y) target := by
  obtain ⟨y,hy,he,hp⟩ := approximate_and_match hν m
    (physicalSpan (Localized.pair z ha)) (Localized.pair_span_mean z ha) T hT v hv E
    (fun r hr => scalar_of_fourier (fourier_of_mode (hmode r hr))) target ht hm ε hε
  obtain ⟨w,c,hc,hrec⟩ := reaches_exists_trajectory_coefficients
    m (Localized.pair z ha) hy (realize_mem_smoothStates m v hv)
  refine ⟨y,w,c,hc,hrec,fun t => Localized.pair_span_mean z ha _ (w.force_mem t),?_,he,hp⟩
  have h₀ := variation_of_reaches (x := state m v hv) (y := y)
    (Localized.pair_span_mean z ha) hy
  have h₁ := mean_eq_of_sub_mem h₀
  change Registry.mean (measure m y) = Registry.mean (realization m (realize m v)) at h₁
  rwa [hm,← realization_realize m]

end ControlFoundations.FamilyPhysical
