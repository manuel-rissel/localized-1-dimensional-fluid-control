module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughWeakTimeIntegral
public import FlowAnalysis.PeriodRoughTrajectories

@[expose] public section

/-!
# Weak time-integral identities on every genuine period torus

Every native period-L rough trajectory normalizes to an actual unit-period
trajectory, with no assumption about its origin.  The state, physical fields,
finite switching set, controls, and physical equation are all transported.
The genuine Haar L2 test pairing has the exact factor L² under simultaneous
velocity and test scaling.  Transporting the proved integrable observations
therefore gives time-integral balances through all switches and the rough
initial time, for every native smooth solenoidal spatial test.
-/

noncomputable section

namespace FlowAnalysis.PeriodWeakTimeIntegral

open Set MeasureTheory PeriodGeometry PeriodRealSobolev TorusSobolev
open RealOrderPhysicalTrajectories PhysicalStress
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

theorem normalize_realize {L : ℝ} (hL : 0 < L) (r : ℝ) (u : Field L) :
    normalize hL r (realize hL r u) =
      realizeReal r ((PeriodGeometry.rescale hL).symm u) := by
  obtain ⟨v, rfl⟩ := (PeriodGeometry.rescale hL).surjective u
  rw [realize_rescale, normalize_rescale, (PeriodGeometry.rescale hL).symm_apply_apply]

theorem normalize_rhs {L : ℝ} (hL : 0 < L) (r ν : ℝ) (u f : Field L) :
    normalize hL r (PeriodRoughTrajectories.rhs hL r ν u f) =
      rhsReal r (ν / L ^ 2) ((PeriodGeometry.rescale hL).symm u)
        ((PeriodGeometry.rescale hL).symm f) := by
  obtain ⟨v, rfl⟩ := (PeriodGeometry.rescale hL).surjective u
  obtain ⟨g, rfl⟩ := (PeriodGeometry.rescale hL).surjective f
  rw [PeriodRoughTrajectories.rhs_rescale, normalize_rescale,
    (PeriodGeometry.rescale hL).symm_apply_apply, (PeriodGeometry.rescale hL).symm_apply_apply]

/-- Reverse transport applies to every native trajectory.  Its data need
not have been constructed by the forward period adapter. -/
def normalizedTrajectory {L : ℝ} (hL : 0 < L) {r ν T : ℝ}
    {E : Submodule ℝ (Field L)} {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
    (w : PeriodRoughTrajectories.Trajectory hL r ν E T x y) :
    RoughPhysicalTrajectories.Trajectory r (ν / L ^ 2)
      (E.comap (PeriodGeometry.rescale hL).toLinearMap) T
      (normalize hL ((0 : ℕ) : ℝ) x) (normalize hL r y) where
  order_nonneg := w.order_nonneg
  duration_pos := w.duration_pos
  state := fun t => normalize hL ((0 : ℕ) : ℝ) (w.state t)
  state_continuous := (normalize hL ((0 : ℕ) : ℝ)).continuous.comp w.state_continuous
  smoothState := fun t => (PeriodGeometry.rescale hL).symm (w.smoothState t)
  state_matches := by
    intro t ht
    rw [← realizeReal_nat 0, ← normalize_realize, w.state_matches t ht]
  force := fun t => (PeriodGeometry.rescale hL).symm (w.force t)
  switches := w.switches
  force_measurable := by
    simpa only [normalize_realize, Function.comp_def] using
      (normalize hL r).continuous.comp_stronglyMeasurable w.force_measurable
  force_continuous := by
    intro t ht
    simpa only [normalize_realize, Function.comp_def] using
      (normalize hL r).continuous.continuousAt.comp (w.force_continuous t ht)
  force_bounded := by
    obtain ⟨C, hC, hb⟩ := w.force_bounded
    refine ⟨‖normalize hL r‖ * C, mul_nonneg (norm_nonneg _) hC, fun t => ?_⟩
    rw [← normalize_realize]
    exact ((normalize hL r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _))
  force_mem := by
    intro t
    change PeriodGeometry.rescale hL ((PeriodGeometry.rescale hL).symm (w.force t)) ∈ E
    rw [(PeriodGeometry.rescale hL).apply_symm_apply]
    exact w.force_mem t
  state_divergence := by
    intro t ht p
    rw [PeriodControl.divergence_normalize]
    exact w.state_divergence t ht _
  equation := by
    intro t ht hs
    simpa only [normalize_realize, normalize_rhs, Function.comp_def] using
      (normalize hL r).hasFDerivAt.comp_hasDerivAt t (w.equation t ht hs)
  initial := by rw [w.initial]
  terminal := by rw [← normalize_realize, w.terminal]

@[simp] theorem normalizedTrajectory_state {L : ℝ} (hL : 0 < L) {r ν T : ℝ}
    {E : Submodule ℝ (Field L)} {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
    (w : PeriodRoughTrajectories.Trajectory hL r ν E T x y) (t : ℝ) :
    (normalizedTrajectory hL w).state t = normalize hL ((0 : ℕ) : ℝ) (w.state t) := rfl

/-- The native genuine Haar L2 observation, with no choice of smooth
representative of the rough state. -/
def testPair {L : ℝ} (hL : 0 < L) (φ : Field L) : Space hL ((0 : ℕ) : ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (((innerSL ℂ (realize hL ((0 : ℕ) : ℝ) φ).val).comp
      (PeriodRealSobolev.inclusion hL ((0 : ℕ) : ℝ) (by norm_num))).restrictScalars ℝ)

@[simp] theorem testPair_apply {L : ℝ} (hL : 0 < L) (φ : Field L)
    (u : Space hL ((0 : ℕ) : ℝ)) :
    testPair hL φ u = (inner ℂ (realize hL ((0 : ℕ) : ℝ) φ).val u.val).re := rfl

/-- Both physical velocity and physical test acquire amplitude L; the
normalized Haar pairing therefore acquires L². -/
theorem testPair_rescale {L : ℝ} (hL : 0 < L) (φ : RealSmoothSobolev.SmoothField)
    (u : Sobolev ((0 : ℕ) : ℝ)) :
    testPair hL (PeriodGeometry.rescale hL φ)
        (PeriodRealSobolev.rescale hL ((0 : ℕ) : ℝ) u) =
      L ^ 2 * RoughWeakTimeIntegral.testPair φ u := by
  rw [testPair_apply, ← (PeriodL2.pullback hL).inner_map_map]
  change (inner ℂ
    (coordinate hL ((0 : ℕ) : ℝ) (realize hL ((0 : ℕ) : ℝ)
      (PeriodGeometry.rescale hL φ))).val
    (coordinate hL ((0 : ℕ) : ℝ) (PeriodRealSobolev.rescale hL ((0 : ℕ) : ℝ) u)).val).re = _
  rw [realize_rescale, coordinate_rescale, coordinate_rescale, realizeReal_nat]
  change (inner ℂ (L • (RealSmoothSobolev.realize 0 φ).val) (L • u.val)).re = _
  rw [← algebraMap_smul ℂ L (RealSmoothSobolev.realize 0 φ).val,
    ← algebraMap_smul ℂ L u.val]
  simp only [RCLike.algebraMap_eq_ofReal, inner_smul_real_left,
    inner_smul_real_right, Complex.smul_re, smul_eq_mul, RoughWeakTimeIntegral.testPair_apply]
  ring

theorem testPair_normalize {L : ℝ} (hL : 0 < L) (φ : Field L)
    (u : Space hL ((0 : ℕ) : ℝ)) :
    testPair hL φ u = L ^ 2 * RoughWeakTimeIntegral.testPair
      ((PeriodGeometry.rescale hL).symm φ) (normalize hL ((0 : ℕ) : ℝ) u) := by
  conv_lhs => rw [← (PeriodGeometry.rescale hL).apply_symm_apply φ,
    ← rescale_normalize hL ((0 : ℕ) : ℝ) u]
  exact testPair_rescale hL _ _

/-- The pairing is literally the sum of the native spatial Haar integrals
against the prescribed smooth quotient test. -/
theorem testPair_integral {L : ℝ} (hL : 0 < L) (φ : Field L)
    (u : Space hL ((0 : ℕ) : ℝ)) :
    testPair hL φ u =
      (∑ i : Fin 2, ∫ q, inner ℂ (PeriodFourier.vectorQuotient hL φ q i) (u.val i q)
        ∂PeriodFourier.haar hL).re := by
  rw [testPair_apply, PiLp.inner_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  rw [L2.inner_def, realize_underlying]
  apply integral_congr_ae
  filter_upwards [PeriodL2.ofContinuous_component_ae hL (PeriodFourier.vectorQuotient hL φ) i]
    with q hq
  exact congrArg (fun z : ℂ => inner ℂ z (u.val i q)) hq

theorem test_integrand_integrable {L : ℝ} (hL : 0 < L) (φ : Field L)
    (u : Space hL ((0 : ℕ) : ℝ)) (i : Fin 2) :
    Integrable (fun q => inner ℂ (PeriodFourier.vectorQuotient hL φ q i) (u.val i q))
      (PeriodFourier.haar hL) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) ((realize hL ((0 : ℕ) : ℝ) φ).val i) (u.val i)
  rw [realize_underlying] at hi
  apply hi.congr
  filter_upwards [PeriodL2.ofContinuous_component_ae hL (PeriodFourier.vectorQuotient hL φ) i]
    with q hq
  exact congrArg (fun z : ℂ => inner ℂ z (u.val i q)) hq

/-- The ordinary-volume observation is L² times normalized Haar pairing. -/
def volumeTestPair {L : ℝ} (hL : 0 < L) (φ : Field L) :
    Space hL ((0 : ℕ) : ℝ) →L[ℝ] ℝ := L ^ 2 • testPair hL φ

@[simp] theorem volumeTestPair_apply {L : ℝ} (hL : 0 < L) (φ : Field L)
    (u : Space hL ((0 : ℕ) : ℝ)) :
    volumeTestPair hL φ u = L ^ 2 * testPair hL φ u := rfl

/-- The volume normalization agrees with the actual canonical product
volume on the physical quotient, not a renamed probability measure. -/
theorem volumeTestPair_integral {L : ℝ} (hL : 0 < L) (φ : Field L)
    (u : Space hL ((0 : ℕ) : ℝ)) :
    volumeTestPair hL φ u =
      (∑ i : Fin 2, ∫ q, inner ℂ (PeriodFourier.vectorQuotient hL φ q i) (u.val i q)
        ∂PeriodVolumeNormalization.volume hL).re := by
  rw [volumeTestPair_apply, testPair_integral]
  simp only [PeriodVolumeNormalization.integral_volume, ← Finset.smul_sum, Complex.smul_re,
    smul_eq_mul]

theorem volume_test_integrand_integrable {L : ℝ} (hL : 0 < L) (φ : Field L)
    (u : Space hL ((0 : ℕ) : ℝ)) (i : Fin 2) :
    Integrable (fun q => inner ℂ (PeriodFourier.vectorQuotient hL φ q i) (u.val i q))
      (PeriodVolumeNormalization.volume hL) := by
  rw [PeriodVolumeNormalization.volume_eq_smul_haar]
  exact (test_integrand_integrable hL φ u i).smul_measure ENNReal.ofReal_ne_top

section Trajectory

variable {L : ℝ} {hL : 0 < L} {r ν T : ℝ} {E : Submodule ℝ (Field L)}
  {x : Space hL ((0 : ℕ) : ℝ)} {y : Space hL r}
  (w : PeriodRoughTrajectories.Trajectory hL r ν E T x y)

/-- Observation of the actual native physical right-hand side. -/
def testedRhs (φ : Field L) (t : ℝ) : ℝ :=
  testPair hL φ (PeriodRoughTrajectories.rhs hL ((0 : ℕ) : ℝ) ν
    (w.smoothState t) (w.force t))

theorem testedRhs_normalize (φ : Field L) (t : ℝ) :
    testedRhs w φ t = L ^ 2 * RoughWeakTimeIntegral.testedRhs (normalizedTrajectory hL w)
      ((PeriodGeometry.rescale hL).symm φ) t := by
  rw [testedRhs, testPair_normalize, normalize_rhs, rhsReal_nat]
  rfl

theorem test_hasDerivAt (φ : Field L) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches) :
    HasDerivAt (fun q => testPair hL φ (w.state q)) (testedRhs w φ t) t := by
  have hd := (RoughWeakTimeIntegral.test_hasDerivAt (normalizedTrajectory hL w)
    ((PeriodGeometry.rescale hL).symm φ) ht hs).const_mul (L ^ 2)
  have he : (fun q => testPair hL φ (w.state q)) = fun q => L ^ 2 *
      RoughWeakTimeIntegral.testPair ((PeriodGeometry.rescale hL).symm φ)
        ((normalizedTrajectory hL w).state q) := funext fun q => testPair_normalize hL φ _
  rw [he, testedRhs_normalize]
  exact hd

theorem testedRhs_integrableOn (φ : Field L)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    IntegrableOn (testedRhs w φ) (Icc 0 T) := by
  have hi := RoughWeakTimeIntegral.testedRhs_integrableOn (normalizedTrajectory hL w)
    ((PeriodGeometry.rescale hL).symm φ)
    (fun p => by rw [PeriodControl.divergence_normalize]; exact hφ _)
  exact (hi.const_mul (L ^ 2)).congr
    (Filter.Eventually.of_forall fun t => (testedRhs_normalize w φ t).symm)

theorem testedRhs_intervalIntegrable (φ : Field L)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    IntervalIntegrable (testedRhs w φ) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le w.duration_pos.le).mpr
    (testedRhs_integrableOn w φ hφ)

/-- Exact native time balance starts at the actual rough initial trace
and crosses every finite switching time. -/
theorem integral_testedRhs_eq (φ : Field L)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ q in (0 : ℝ)..t, testedRhs w φ q) = testPair hL φ (w.state t) - testPair hL φ x := by
  have h := RoughWeakTimeIntegral.integral_testedRhs_eq (normalizedTrajectory hL w)
    ((PeriodGeometry.rescale hL).symm φ)
    (fun p => by rw [PeriodControl.divergence_normalize]; exact hφ _) ht
  simp_rw [testedRhs_normalize]
  rw [intervalIntegral.integral_const_mul, h, testPair_normalize, testPair_normalize]
  rw [normalizedTrajectory_state]
  ring

/-- Every native smooth solenoidal spatial test and separated C1 time
test has the distributional time identity, including both endpoint terms
and all finite switches. -/
theorem time_test_integral_zero (φ : Field L)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hηT : η T = 0) :
    (∫ t in (0 : ℝ)..T,
      deriv η t * testPair hL φ (w.state t) + η t * testedRhs w φ t) = 0 := by
  have h := RoughWeakTimeIntegral.time_test_integral_zero (normalizedTrajectory hL w)
    ((PeriodGeometry.rescale hL).symm φ)
    (fun p => by rw [PeriodControl.divergence_normalize]; exact hφ _) η hη hη0 hηT
  have he : (fun t => deriv η t * testPair hL φ (w.state t) + η t * testedRhs w φ t) =
      fun t => L ^ 2 * (deriv η t * RoughWeakTimeIntegral.testPair
        ((PeriodGeometry.rescale hL).symm φ) ((normalizedTrajectory hL w).state t) +
          η t * RoughWeakTimeIntegral.testedRhs (normalizedTrajectory hL w)
            ((PeriodGeometry.rescale hL).symm φ) t) := by
    funext t
    rw [testPair_normalize, testedRhs_normalize, normalizedTrajectory_state]
    ring
  rw [he, intervalIntegral.integral_const_mul, h, mul_zero]

/-- Observation of the same physical RHS using ordinary spatial volume. -/
def volumeTestedRhs (φ : Field L) (t : ℝ) : ℝ :=
  volumeTestPair hL φ (PeriodRoughTrajectories.rhs hL ((0 : ℕ) : ℝ) ν
    (w.smoothState t) (w.force t))

@[simp] theorem volumeTestedRhs_apply (φ : Field L) (t : ℝ) :
    volumeTestedRhs w φ t = L ^ 2 * testedRhs w φ t := rfl

theorem volumeTestedRhs_integrableOn (φ : Field L)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0) :
    IntegrableOn (volumeTestedRhs w φ) (Icc 0 T) :=
  (testedRhs_integrableOn w φ hφ).const_mul (L ^ 2)

/-- The exact initial-to-time balance with the actual ordinary spatial
volume pairing. Only the observation normalization changes; time does not. -/
theorem integral_volumeTestedRhs_eq (φ : Field L)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ q in (0 : ℝ)..t, volumeTestedRhs w φ q) =
      volumeTestPair hL φ (w.state t) - volumeTestPair hL φ x := by
  simp only [volumeTestedRhs_apply, volumeTestPair_apply]
  rw [intervalIntegral.integral_const_mul, integral_testedRhs_eq w φ hφ ht]
  ring

/-- The separated-test time identity also uses the actual ordinary-volume
spatial pairing, with its L² normalization explicitly proved above. -/
theorem volume_time_test_integral_zero (φ : Field L)
    (hφ : ∀ p, divergence (φ : Plane → Plane) p = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hηT : η T = 0) :
    (∫ t in (0 : ℝ)..T,
      deriv η t * volumeTestPair hL φ (w.state t) + η t * volumeTestedRhs w φ t) = 0 := by
  have he : (fun t => deriv η t * volumeTestPair hL φ (w.state t) + η t * volumeTestedRhs w φ t) =
      fun t => L ^ 2 * (deriv η t * testPair hL φ (w.state t) + η t * testedRhs w φ t) := by
    funext t
    rw [volumeTestPair_apply, volumeTestedRhs_apply]
    ring
  rw [he, intervalIntegral.integral_const_mul, time_test_integral_zero w φ hφ η hη hη0 hηT,
    mul_zero]

end Trajectory

end FlowAnalysis.PeriodWeakTimeIntegral
