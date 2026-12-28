module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LensConcentration

@[expose] public section

/-!
# Actual rotations of the normalized lens stress

Rotations are constructed by conjugating complex multiplication by a unit
complex number through the genuine continuous linear equivalence with the
product coordinate plane. Their preservation of two-dimensional Lebesgue
measure is proved, not assumed. All subsequent kernels are rotations and
finite linear combinations of the actual vortex-derived lens entries.
-/

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace FlowAnalysis.LensRotation

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

/-- A genuine counterclockwise planar rotation, on the product normed space. -/
def rotation (a : Circle) : Plane ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.trans
    ((_root_.rotation a).toContinuousLinearEquiv.trans Complex.equivRealProdCLM)

theorem rotation_formula (a : Circle) (p : Plane) :
    rotation a p = ((a : ℂ).re * p.1 - (a : ℂ).im * p.2,
      (a : ℂ).im * p.1 + (a : ℂ).re * p.2) := by
  simp [rotation, _root_.rotation_apply, Complex.equivRealProdCLM_symm_apply,
    Complex.mul_re, Complex.mul_im, mul_comm, add_comm]

/-- The squared-coordinate identity defining a unit complex number. -/
theorem coordinates_unit (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (a : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  nlinarith

theorem rotation_radiusSquared (a : Circle) (p : Plane) :
    (rotation a p).1 ^ 2 + (rotation a p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [rotation_formula]
  dsimp only
  calc
    _ = ((a : ℂ).re ^ 2 + (a : ℂ).im ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    _ = _ := by rw [coordinates_unit, one_mul]

theorem rotation_measurePreserving (a : Circle) :
    MeasurePreserving (rotation a) volume volume := by
  have h₁ := Complex.volume_preserving_equiv_real_prod.symm
  have h₂ := (_root_.rotation a).measurePreserving
  have h₃ := Complex.volume_preserving_equiv_real_prod
  exact h₃.comp (h₂.comp h₁)

theorem rotation_symm_measurePreserving (a : Circle) :
    MeasurePreserving (rotation a).symm volume volume := by
  exact (rotation_measurePreserving a).symm
    (rotation a).toHomeomorph.toMeasurableEquiv

theorem integral_rotation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Circle) (f : Plane → E) : (∫ p, f (rotation a p)) = ∫ p, f p := by
  exact (rotation_measurePreserving a).integral_comp
    (rotation a).toHomeomorph.toMeasurableEquiv.measurableEmbedding f

theorem integral_rotation_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Circle) (f : Plane → E) : (∫ p, f ((rotation a).symm p)) = ∫ p, f p := by
  exact (rotation_symm_measurePreserving a).integral_comp
    (rotation a).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

/-- The exact radial vortex is equivariant under the constructed rotation. -/
theorem smallW_rotation (a : Circle) (R : ℝ) (p : Plane) :
    Cutoff.smallW R (rotation a p) = rotation a (Cutoff.smallW R p) := by
  dsimp only [Cutoff.smallW]
  rw [rotation_radiusSquared]
  simp only [rotation_formula]
  ext <;> dsimp only <;> ring

/-- Rotating one of the genuine scalar entries by pullback of the inverse. -/
def rotatedScalar (a : Circle) (entry : Entry) (R η : ℝ) (p : Plane) : ℝ :=
  LensConcentration.kernel entry R η ((rotation a).symm p)

theorem rotatedScalar_integrable (a : Circle) {R : ℝ} (hR : 0 < R)
    (η : ℝ) (entry : Entry) : Integrable (rotatedScalar a entry R η) := by
  exact (rotation_symm_measurePreserving a).integrable_comp_of_integrable
    (LensConcentration.kernel_integrable hR η entry)

theorem integral_rotatedScalar (a : Circle) (entry : Entry) (R η : ℝ) :
    (∫ p, rotatedScalar a entry R η p) = ∫ p, LensConcentration.kernel entry R η p :=
  integral_rotation_symm a _

theorem integral_norm_rotatedScalar (a : Circle) (entry : Entry) (R η : ℝ) :
    (∫ p, ‖rotatedScalar a entry R η p‖) = ∫ p, ‖LensConcentration.kernel entry R η p‖ := by
  exact integral_rotation_symm a (fun p => ‖LensConcentration.kernel entry R η p‖)

/-- The norm bound uses the actual operator norm in the product maximum norm;
it does not incorrectly identify that norm with the Euclidean norm. -/
theorem rotatedScalar_support (a : Circle) (entry : Entry) (R η : ℝ) (p : Plane)
    (hp : rotatedScalar a entry R η p ≠ 0) :
    ‖p‖ ≤ ‖(rotation a : Plane →L[ℝ] Plane)‖ * LensConcentration.supportRadius R η := by
  have hq := LensConcentration.kernel_support R η entry ((rotation a).symm p) hp
  calc
    ‖p‖ = ‖rotation a ((rotation a).symm p)‖ := by rw [ContinuousLinearEquiv.apply_symm_apply]
    _ ≤ ‖(rotation a : Plane →L[ℝ] Plane)‖ * ‖(rotation a).symm p‖ :=
      (rotation a : Plane →L[ℝ] Plane).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (norm_nonneg _)

/-- Coefficients of `R S Rᵀ` in the three independent symmetric entries. -/
def coefficient (a : Circle) (target source : Entry) : ℝ :=
  let c := (a : ℂ).re
  let s := (a : ℂ).im
  match target, source with
  | .nn, .nn => c ^ 2
  | .nn, .ee => s ^ 2
  | .nn, .ne => -2 * c * s
  | .ee, .nn => s ^ 2
  | .ee, .ee => c ^ 2
  | .ee, .ne => 2 * c * s
  | .ne, .nn => c * s
  | .ne, .ee => -c * s
  | .ne, .ne => c ^ 2 - s ^ 2

/-- The actual normalized tensor entry after changing both spatial and vector
coordinates by the rotation. -/
def kernel (a : Circle) (entry : Entry) (R η : ℝ) (p : Plane) : ℝ :=
  ∑ source : Entry, coefficient a entry source * rotatedScalar a source R η p

def limitMass (a : Circle) (entry : Entry) : ℝ :=
  ∑ source : Entry, coefficient a entry source * LensConcentration.limitMass source

/-- A fixed finite bound sufficient for concentration. No optimal constant
or Euclidean operator norm is required. -/
def variationBound (a : Circle) (entry : Entry) : ℝ :=
  ∑ source : Entry, |coefficient a entry source|

theorem sum_entries (f : Entry → ℝ) :
    ∑ entry : Entry, f entry = f .nn + f .ee + f .ne := by
  have h : (Finset.univ : Finset Entry) = {.nn, .ee, .ne} := by
    ext entry
    cases entry <;> simp
  rw [h]
  simp [add_assoc]

/-- The rotated normal and tangent directions. -/
def normal (a : Circle) : Plane := ((a : ℂ).re, (a : ℂ).im)
def tangent (a : Circle) : Plane := (-(a : ℂ).im, (a : ℂ).re)

theorem rotation_normal (a : Circle) : rotation a (1, 0) = normal a := by
  simp [rotation_formula, normal]

theorem rotation_tangent (a : Circle) : rotation a (0, 1) = tangent a := by
  simp [rotation_formula, tangent]

theorem tangent_unit (a : Circle) : (tangent a).1 ^ 2 + (tangent a).2 ^ 2 = 1 := by
  simpa [tangent, add_comm] using coordinates_unit a

/-- Every Euclidean unit direction occurs as the tangent of an actual rotation. -/
def rotationWithTangent (e : Plane) (he : e.1 ^ 2 + e.2 ^ 2 = 1) : Circle :=
  ⟨⟨e.2, -e.1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have hs : ‖(⟨e.2, -e.1⟩ : ℂ)‖ ^ 2 = 1 := by
      have h := Complex.sq_norm (⟨e.2, -e.1⟩ : ℂ)
      rw [Complex.normSq_apply] at h
      dsimp only at h
      nlinarith
    nlinarith [norm_nonneg (⟨e.2, -e.1⟩ : ℂ)]⟩

theorem rotationWithTangent_tangent (e : Plane) (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    tangent (rotationWithTangent e he) = e := by
  ext <;> simp [tangent, rotationWithTangent]

/-- The limiting tensor is precisely minus the tangent rank-one tensor. -/
def negativeRankOne (v : Plane) : Entry → ℝ
  | .nn => -(v.1 * v.1)
  | .ee => -(v.2 * v.2)
  | .ne => -(v.1 * v.2)

theorem limitMass_eq_negativeRankOne (a : Circle) (entry : Entry) :
    limitMass a entry = negativeRankOne (tangent a) entry := by
  cases entry <;>
    simp [limitMass, sum_entries, coefficient, LensConcentration.limitMass,
      negativeRankOne, tangent] <;> ring

/-- The three independent entries of the actual symmetric mixed tensor. -/
def mixedEntry (entry : Entry) (v w : Plane) : ℝ :=
  match entry with
  | .nn => v.1 * w.1 + w.1 * v.1
  | .ee => v.2 * w.2 + w.2 * v.2
  | .ne => v.1 * w.2 + w.1 * v.2

theorem mixedEntry_rotation (a : Circle) (entry : Entry) (v w : Plane) :
    mixedEntry entry (rotation a v) (rotation a w) =
      ∑ source : Entry, coefficient a entry source * mixedEntry source v w := by
  cases entry <;> simp [mixedEntry, rotation_formula, sum_entries, coefficient] <;> ring

theorem original_kernel_mixedEntry (entry : Entry) (R η : ℝ) (p : Plane) :
    LensConcentration.kernel entry R η p =
      mixedEntry entry (LensKernel.vortexMinus R η p) (LensKernel.vortexPlus R η p) /
        LensKernel.mass R η := by
  cases entry with
  | nn =>
    exact congrArg (fun v => v / LensKernel.mass R η)
      (LensKernel.nnDensity_from_vortices R η p)
  | ee =>
    exact congrArg (fun v => v / LensKernel.mass R η)
      (LensKernel.eeDensity_from_vortices R η p)
  | ne =>
    exact congrArg (fun v => v / LensKernel.mass R η)
      (LensKernel.neDensity_from_vortices R η p)

/-- Physical translates of the actual radial seed, with rotated centers. -/
def vortexMinus (a : Circle) (R η : ℝ) (p : Plane) : Plane :=
  Cutoff.smallW R (p + rotation a ((2 * R - η) / 2, 0))

def vortexPlus (a : Circle) (R η : ℝ) (p : Plane) : Plane :=
  Cutoff.smallW R (p - rotation a ((2 * R - η) / 2, 0))

theorem vortexMinus_rotation (a : Circle) (R η : ℝ) (p : Plane) :
    vortexMinus a R η p = rotation a
      (LensKernel.vortexMinus R η ((rotation a).symm p)) := by
  have h : p + rotation a ((2 * R - η) / 2, 0) =
      rotation a ((rotation a).symm p + ((2 * R - η) / 2, 0)) := by
    simp
  rw [vortexMinus, h, smallW_rotation]
  simp [LensKernel.vortexMinus]
  congr 1
  ext <;> simp

theorem vortexPlus_rotation (a : Circle) (R η : ℝ) (p : Plane) :
    vortexPlus a R η p = rotation a
      (LensKernel.vortexPlus R η ((rotation a).symm p)) := by
  have h : p - rotation a ((2 * R - η) / 2, 0) =
      rotation a ((rotation a).symm p - ((2 * R - η) / 2, 0)) := by
    simp
  rw [vortexPlus, h, smallW_rotation]
  simp [LensKernel.vortexPlus]
  congr 1
  ext <;> simp

/-- The rotated kernel is the actual normalized mixed stress of two
physically translated seed vortices, not merely a formal tensor transform. -/
theorem kernel_from_vortices (a : Circle) (entry : Entry) (R η : ℝ) (p : Plane) :
    kernel a entry R η p =
      mixedEntry entry (vortexMinus a R η p) (vortexPlus a R η p) / LensKernel.mass R η := by
  rw [vortexMinus_rotation, vortexPlus_rotation, mixedEntry_rotation]
  simp only [kernel, rotatedScalar, original_kernel_mixedEntry,
    Finset.sum_div, mul_div_assoc]

theorem variationBound_nonneg (a : Circle) (entry : Entry) : 0 ≤ variationBound a entry :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem kernel_integrable (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ) (entry : Entry) :
    Integrable (kernel a entry R η) := by
  exact integrable_finsetSum _ (fun source _ =>
    (rotatedScalar_integrable a hR η source).const_mul _)

theorem integral_kernel (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ) (entry : Entry) :
    (∫ p, kernel a entry R η p) =
      ∑ source : Entry, coefficient a entry source *
        ∫ p, LensConcentration.kernel source R η p := by
  change (∫ p, ∑ source : Entry, coefficient a entry source * rotatedScalar a source R η p) = _
  rw [integral_finsetSum _ (fun source _ =>
    (rotatedScalar_integrable a hR η source).const_mul _)]
  apply Finset.sum_congr rfl
  intro source _
  rw [integral_const_mul, integral_rotatedScalar]

theorem kernel_support (a : Circle) (entry : Entry) (R η : ℝ) (p : Plane)
    (hp : kernel a entry R η p ≠ 0) :
    ‖p‖ ≤ ‖(rotation a : Plane →L[ℝ] Plane)‖ * LensConcentration.supportRadius R η := by
  by_contra hn
  apply hp
  apply Finset.sum_eq_zero
  intro source _
  have hz : rotatedScalar a source R η p = 0 := by
    by_contra h
    exact hn (rotatedScalar_support a source R η p h)
  rw [hz, mul_zero]

theorem kernel_integral_norm_le (a : Circle) {R η : ℝ} (hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) (entry : Entry) :
    (∫ p, ‖kernel a entry R η p‖) ≤ variationBound a entry := by
  calc
    _ ≤ ∫ p, ∑ source : Entry,
        |coefficient a entry source| * ‖rotatedScalar a source R η p‖ := by
      apply integral_mono (kernel_integrable a hR η entry).norm
        (integrable_finsetSum _ (fun source _ =>
          (rotatedScalar_integrable a hR η source).norm.const_mul _))
      intro p
      simpa only [kernel, norm_mul, Real.norm_eq_abs] using
        norm_sum_le (s := Finset.univ)
          (f := fun source => coefficient a entry source * rotatedScalar a source R η p)
    _ = ∑ source : Entry, |coefficient a entry source| *
        ∫ p, ‖LensConcentration.kernel source R η p‖ := by
      rw [integral_finsetSum _ (fun source _ =>
        (rotatedScalar_integrable a hR η source).norm.const_mul _)]
      apply Finset.sum_congr rfl
      intro source _
      rw [integral_const_mul, integral_norm_rotatedScalar]
    _ ≤ variationBound a entry := by
      apply Finset.sum_le_sum
      intro source _
      exact (mul_le_mul_of_nonneg_left
        (LensConcentration.kernel_integral_norm_le_one hR hη hηR source)
        (abs_nonneg _)).trans_eq (mul_one _)

theorem kernel_mass_tendsto (a : Circle) {ι : Type*} {l : Filter ι}
    {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry) :
    Tendsto (fun i => ∫ p, kernel a entry R (η i) p) l (𝓝 (limitMass a entry)) := by
  simp_rw [integral_kernel a hR, limitMass]
  exact tendsto_finsetSum _ (fun source _ =>
    (LensConcentration.kernel_mass_tendsto hR hadmissible hηlim source).const_mul _)

theorem tendstoUniformly_directionalWord (a : Circle) {ι : Type*} {l : Filter ι}
    {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry)
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : List Plane) :
    TendstoUniformly
      (fun i x => Concentration.directionalWord directions
        (Concentration.testConvolution φ (kernel a entry R (η i)) volume) x)
      (Concentration.directionalWord directions (fun x => φ x • limitMass a entry)) l := by
  apply Concentration.tendstoUniformly_directionalWord_testConvolution hcompact hφ
    (fun i => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (fun i => kernel_integrable a hR (η i) entry)
    (fun i => Eventually.of_forall (kernel_support a entry R (η i)))
    (fun i => kernel_integral_norm_le a hR (hadmissible i).1 (hadmissible i).2 entry)
  · simpa only [LensConcentration.supportRadius, mul_zero] using (LensConcentration.supportRadius_tendsto R hηlim).const_mul
      ‖(rotation a : Plane →L[ℝ] Plane)‖
  · exact kernel_mass_tendsto a hR hadmissible hηlim entry

/-- The same actual convergence is simultaneous for any finite collection
of directional derivative words. -/
theorem tendstoUniformly_finite_directionalWords (a : Circle) {ι D : Type*} [Finite D]
    {l : Filter ι} {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0)) (entry : Entry)
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : D → List Plane) :
    TendstoUniformly
      (fun i (p : D × Plane) => Concentration.directionalWord (directions p.1)
        (Concentration.testConvolution φ (kernel a entry R (η i)) volume) p.2)
      (fun p => Concentration.directionalWord (directions p.1)
        (fun x => φ x • limitMass a entry) p.2) l := by
  apply Concentration.tendstoUniformly_finite_directionalWords_testConvolution hcompact hφ
    (fun i => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (fun i => kernel_integrable a hR (η i) entry)
    (fun i => Eventually.of_forall (kernel_support a entry R (η i)))
    (fun i => kernel_integral_norm_le a hR (hadmissible i).1 (hadmissible i).2 entry)
  · simpa only [LensConcentration.supportRadius, mul_zero] using (LensConcentration.supportRadius_tendsto R hηlim).const_mul
      ‖(rotation a : Plane →L[ℝ] Plane)‖
  · exact kernel_mass_tendsto a hR hadmissible hηlim entry

/-- Rotated concentration in every symmetric entry and each member of any
finite family of actual directional derivatives. -/
theorem tendstoUniformly_all_entries_finite_directionalWords (a : Circle)
    {ι D : Type*} [Finite D] {l : Filter ι} {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : D → List Plane) :
    TendstoUniformly
      (fun i (q : Entry × D × Plane) => Concentration.directionalWord (directions q.2.1)
        (Concentration.testConvolution φ (kernel a q.1 R (η i)) volume) q.2.2)
      (fun q => Concentration.directionalWord (directions q.2.1)
        (fun x => φ x • negativeRankOne (tangent a) q.1) q.2.2) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsingle : ∀ entry, ∀ᶠ i in l, ∀ p : D × Plane,
      dist (Concentration.directionalWord (directions p.1)
        (fun x => φ x • negativeRankOne (tangent a) entry) p.2)
        (Concentration.directionalWord (directions p.1)
          (Concentration.testConvolution φ (kernel a entry R (η i)) volume) p.2) < ε := by
    intro entry
    simpa only [← limitMass_eq_negativeRankOne] using Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_finite_directionalWords a hR hadmissible hηlim entry
        hcompact hφ directions) ε hε
  filter_upwards [Filter.eventually_all.2 hsingle] with i hi q
  exact hi q.1 q.2

/-- The final theorem is available for every prescribed Euclidean unit
direction, with an explicitly constructed rotating parameter. -/
theorem tendstoUniformly_prescribed_unit_direction
    (e : Plane) (he : e.1 ^ 2 + e.2 ^ 2 = 1)
    {ι D : Type*} [Finite D] {l : Filter ι} {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : D → List Plane) :
    TendstoUniformly
      (fun i (q : Entry × D × Plane) => Concentration.directionalWord (directions q.2.1)
        (Concentration.testConvolution φ
          (kernel (rotationWithTangent e he) q.1 R (η i)) volume) q.2.2)
      (fun q => Concentration.directionalWord (directions q.2.1)
        (fun x => φ x • negativeRankOne e q.1) q.2.2) l := by
  simpa only [rotationWithTangent_tangent] using
    tendstoUniformly_all_entries_finite_directionalWords (rotationWithTangent e he)
      hR hadmissible hηlim hcompact hφ directions

/-- Three concrete unit directions whose rank-one tensors span every
symmetric planar tensor. -/
def spanningDirection : Entry → Plane
  | .nn => (1, 0)
  | .ee => (0, 1)
  | .ne => (1 / Real.sqrt 2, 1 / Real.sqrt 2)

theorem spanningDirection_unit (entry : Entry) :
    (spanningDirection entry).1 ^ 2 + (spanningDirection entry).2 ^ 2 = 1 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ (0 : ℝ) := by nlinarith
  cases entry <;> simp only [spanningDirection]
  · norm_num
  · norm_num
  · field_simp [hn]
    nlinarith

def spanningRotation (entry : Entry) : Circle :=
  rotationWithTangent (spanningDirection entry) (spanningDirection_unit entry)

theorem spanningRotation_tangent (entry : Entry) :
    tangent (spanningRotation entry) = spanningDirection entry :=
  rotationWithTangent_tangent _ _

/-- A direct link from the three actual rotated limiting masses to the
whole three-dimensional space of symmetric tensor entries. -/
theorem three_direction_spanning (S : Entry → ℝ) :
    S = (-(S .nn - S .ne)) • limitMass (spanningRotation .nn) +
      (-(S .ee - S .ne)) • limitMass (spanningRotation .ee) +
      (-2 * S .ne) • limitMass (spanningRotation .ne) := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ (0 : ℝ) := by nlinarith
  funext entry
  cases entry <;>
    simp [limitMass_eq_negativeRankOne, spanningRotation_tangent,
      negativeRankOne, spanningDirection]
  all_goals field_simp [hn]
  all_goals simp only [hs]
  all_goals ring

/-- The prescribed-direction theorem is simultaneous over any finite
collection of unit orientations, including the three spanning ones. -/
theorem tendstoUniformly_finite_unit_directions
    {J : Type*} [Finite J] (e : J → Plane)
    (he : ∀ j, (e j).1 ^ 2 + (e j).2 ^ 2 = 1)
    {ι D : Type*} [Finite D] {l : Filter ι} {η : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4)
    (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hcompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (directions : D → List Plane) :
    TendstoUniformly
      (fun i (q : J × Entry × D × Plane) =>
        Concentration.directionalWord (directions q.2.2.1)
          (Concentration.testConvolution φ
            (kernel (rotationWithTangent (e q.1) (he q.1)) q.2.1 R (η i)) volume) q.2.2.2)
      (fun q => Concentration.directionalWord (directions q.2.2.1)
        (fun x => φ x • negativeRankOne (e q.1) q.2.1) q.2.2.2) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsingle : ∀ j, ∀ᶠ i in l, ∀ p : Entry × D × Plane,
      dist (Concentration.directionalWord (directions p.2.1)
        (fun x => φ x • negativeRankOne (e j) p.1) p.2.2)
        (Concentration.directionalWord (directions p.2.1)
          (Concentration.testConvolution φ
            (kernel (rotationWithTangent (e j) (he j)) p.1 R (η i)) volume) p.2.2) < ε := by
    intro j
    exact Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_prescribed_unit_direction (e j) (he j) hR hadmissible hηlim
        hcompact hφ directions) ε hε
  filter_upwards [Filter.eventually_all.2 hsingle] with i hi q
  exact hi q.1 q.2

end

end FlowAnalysis.LensRotation
