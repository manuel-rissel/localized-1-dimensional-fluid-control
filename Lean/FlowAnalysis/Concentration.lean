module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Concentration of signed, vector-valued kernels

For kernels in a real Banach space, shrinking support, a uniform bound on
the integrals of the norms and convergence of the integrals imply uniform
convergence against each bounded Lipschitz scalar test. These hypotheses
allow signed kernels and tensor-valued kernels. For compactly supported
smooth tests, differentiation under the integral gives simultaneous uniform
convergence of finite families of successive directional derivatives.
-/

open MeasureTheory Filter
open scoped Topology NNReal

namespace FlowAnalysis
namespace Concentration

variable {X E : Type*}
  [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}

/-- A genuine Bochner convolution, with the scalar test function in the
second factor and a possibly signed vector-valued kernel in the first. -/
noncomputable def testConvolution (φ : X → ℝ) (K : X → E)
    (μ : Measure X) (x : X) : E :=
  ∫ y, φ (x - y) • K y ∂μ

/-- Bounded continuous scalar tests multiply integrable kernels to give an
integrable convolution integrand.  This rules out the totalized-integral
degeneracy in the estimates below. -/
theorem integrable_testConvolution [CompleteSpace E] {φ : X → ℝ} {K : X → E} {C : ℝ}
    (hφ : Continuous φ) (hbound : ∀ x, ‖φ x‖ ≤ C)
    (hK : Integrable K μ) (x : X) :
    Integrable (fun y => φ (x - y) • K y) μ := by
  apply (hK.norm.const_mul C).mono'
  · exact (hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      hK.aestronglyMeasurable
  · filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound (x - y)) (norm_nonneg _)

omit [BorelSpace X] in
/-- On the support of the kernel, the oscillation of a Lipschitz test is at
most its Lipschitz constant times the support radius. -/
theorem oscillation_integrand_bound {φ : X → ℝ} {K : X → E}
    {L : ℝ≥0} {r : ℝ} (hφ : LipschitzWith L φ) (_hr : 0 ≤ r)
    (hsupport : ∀ᵐ y ∂μ, K y ≠ 0 → ‖y‖ ≤ r) (x : X) :
    ∀ᵐ y ∂μ,
      ‖(φ (x - y) - φ x) • K y‖ ≤ ((L : ℝ) * r) * ‖K y‖ := by
  filter_upwards [hsupport] with y hy
  by_cases hKy : K y = 0
  · simp [hKy]
  · rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖φ (x - y) - φ x‖ ≤ (L : ℝ) * dist (x - y) x :=
        hφ.dist_le_mul (x - y) x
      _ = (L : ℝ) * ‖y‖ := by
        congr 1
        simp
      _ ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_left (hy hKy) L.coe_nonneg

omit [BorelSpace X] in
/-- The oscillation integral is controlled by the actual integral of the
kernel norm.  This is the analytic, signed-kernel step of concentration. -/
theorem norm_oscillation_integral_le [CompleteSpace E] {φ : X → ℝ} {K : X → E}
    {L : ℝ≥0} {r : ℝ} (hφ : LipschitzWith L φ) (hr : 0 ≤ r)
    (hK : Integrable K μ)
    (hsupport : ∀ᵐ y ∂μ, K y ≠ 0 → ‖y‖ ≤ r) (x : X) :
    ‖∫ y, (φ (x - y) - φ x) • K y ∂μ‖ ≤
      ((L : ℝ) * r) * ∫ y, ‖K y‖ ∂μ := by
  calc
    _ ≤ ∫ y, ((L : ℝ) * r) * ‖K y‖ ∂μ :=
      norm_integral_le_of_norm_le (hK.norm.const_mul _)
        (oscillation_integrand_bound hφ hr hsupport x)
    _ = _ := integral_const_mul _ _

/-- Exact decomposition into the test-function oscillation and the error in
the total mass of the kernel. -/
theorem convolution_error_decomposition [CompleteSpace E] {φ : X → ℝ} {K : X → E}
    {C : ℝ} (hφ : Continuous φ) (hbound : ∀ x, ‖φ x‖ ≤ C)
    (hK : Integrable K μ) (M : E) (x : X) :
    testConvolution φ K μ x - φ x • M =
      (∫ y, (φ (x - y) - φ x) • K y ∂μ) +
        φ x • ((∫ y, K y ∂μ) - M) := by
  have hi := integrable_testConvolution hφ hbound hK x
  simp_rw [sub_smul]
  rw [integral_sub hi (hK.fun_smul (φ x)), integral_smul, smul_sub]
  unfold testConvolution
  abel

/-- The explicit uniform-in-`x` estimate, before replacing the integral of
the kernel norm by a common bound. -/
theorem convolution_error_le [CompleteSpace E] {φ : X → ℝ} {K : X → E}
    {L : ℝ≥0} {r C : ℝ} (hφ : LipschitzWith L φ)
    (hbound : ∀ x, ‖φ x‖ ≤ C) (hr : 0 ≤ r) (hK : Integrable K μ)
    (hsupport : ∀ᵐ y ∂μ, K y ≠ 0 → ‖y‖ ≤ r) (M : E) (x : X) :
    ‖testConvolution φ K μ x - φ x • M‖ ≤
      ((L : ℝ) * r) * (∫ y, ‖K y‖ ∂μ) +
        C * ‖(∫ y, K y ∂μ) - M‖ := by
  rw [convolution_error_decomposition hφ.continuous hbound hK M x]
  calc
    _ ≤ ‖∫ y, (φ (x - y) - φ x) • K y ∂μ‖ +
        ‖φ x • ((∫ y, K y ∂μ) - M)‖ := norm_add_le _ _
    _ ≤ ((L : ℝ) * r) * (∫ y, ‖K y‖ ∂μ) +
        C * ‖(∫ y, K y ∂μ) - M‖ := by
      apply add_le_add (norm_oscillation_integral_le hφ hr hK hsupport x)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

/-- The form used for a uniformly bounded family of signed tensor kernels:
`L * r * TV + C * massError`. -/
theorem convolution_error_le_of_l1_bound [CompleteSpace E] {φ : X → ℝ} {K : X → E}
    {L : ℝ≥0} {r C TV : ℝ} (hφ : LipschitzWith L φ)
    (hbound : ∀ x, ‖φ x‖ ≤ C) (hr : 0 ≤ r) (hK : Integrable K μ)
    (hsupport : ∀ᵐ y ∂μ, K y ≠ 0 → ‖y‖ ≤ r)
    (hTV : (∫ y, ‖K y‖ ∂μ) ≤ TV) (M : E) (x : X) :
    ‖testConvolution φ K μ x - φ x • M‖ ≤
      ((L : ℝ) * r) * TV + C * ‖(∫ y, K y ∂μ) - M‖ := by
  exact (convolution_error_le hφ hbound hr hK hsupport M x).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hTV (mul_nonneg L.coe_nonneg hr)) _)

/-- Shrinking support, uniformly bounded integral of the norm, and
convergence of actual total masses imply uniform convergence of the actual
convolutions.  The kernel is vector-valued and need not be nonnegative. -/
theorem tendstoUniformly_testConvolution [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {φ : X → ℝ} {K : ι → X → E}
    {L : ℝ≥0} {r : ι → ℝ} {C TV : ℝ} {M : E}
    (hφ : LipschitzWith L φ) (hbound : ∀ x, ‖φ x‖ ≤ C)
    (hr : ∀ i, 0 ≤ r i) (hK : ∀ i, Integrable (K i) μ)
    (hsupport : ∀ i, ∀ᵐ y ∂μ, K i y ≠ 0 → ‖y‖ ≤ r i)
    (hTV : ∀ i, (∫ y, ‖K i y‖ ∂μ) ≤ TV)
    (hrlim : Tendsto r l (𝓝 0))
    (hMass : Tendsto (fun i => ∫ y, K i y ∂μ) l (𝓝 M)) :
    TendstoUniformly (fun i x => testConvolution φ (K i) μ x)
      (fun x => φ x • M) l := by
  have hlim : Tendsto
      (fun i => ((L : ℝ) * r i) * TV + C * ‖(∫ y, K i y ∂μ) - M‖)
      l (𝓝 0) := by
    simpa using (((hrlim.const_mul (L : ℝ)).mul_const TV).add
      (((hMass.sub (tendsto_const_nhds :
        Tendsto (fun _ : ι => M) l (𝓝 M))).norm).const_mul C))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with i hi x
  rw [dist_comm, dist_eq_norm]
  exact (convolution_error_le_of_l1_bound hφ hbound (hr i) (hK i)
    (hsupport i) (hTV i) M x).trans_lt hi

section Differentiation

variable [NormedSpace ℝ X]

omit [BorelSpace X] [NormedSpace ℝ X] in
/-- Identification with Mathlib's general bilinear convolution. -/
theorem testConvolution_eq_convolution (φ : X → ℝ) (K : X → E) :
    testConvolution φ K μ =
      MeasureTheory.convolution K φ
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip μ := rfl

/-- The actual convolution inherits the differentiability of a compactly
supported test. This invokes Mathlib's proved differentiation-under-integral
theory, rather than adding differentiability as a new assumption. -/
theorem contDiff_testConvolution [CompleteSpace E] {φ : X → ℝ} {K : X → E} {n : ℕ∞}
    (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ n φ)
    (hK : Integrable K μ) : ContDiff ℝ n (testConvolution φ K μ) := by
  rw [testConvolution_eq_convolution]
  exact hcompact.contDiff_convolution_right _ hK.locallyIntegrable hφ

/-- Every compactly supported `C¹` test satisfies the boundedness and
Lipschitz assumptions of the concentration theorem. -/
theorem tendstoUniformly_testConvolution_of_contDiff [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {φ : X → ℝ} {K : ι → X → E}
    {r : ι → ℝ} {TV : ℝ} {M : E}
    (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hr : ∀ i, 0 ≤ r i) (hK : ∀ i, Integrable (K i) μ)
    (hsupport : ∀ i, ∀ᵐ y ∂μ, K i y ≠ 0 → ‖y‖ ≤ r i)
    (hTV : ∀ i, (∫ y, ‖K i y‖ ∂μ) ≤ TV)
    (hrlim : Tendsto r l (𝓝 0))
    (hMass : Tendsto (fun i => ∫ y, K i y ∂μ) l (𝓝 M)) :
    TendstoUniformly (fun i x => testConvolution φ (K i) μ x)
      (fun x => φ x • M) l := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hφ (by norm_num)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hφ.continuous
  exact tendstoUniformly_testConvolution hL hC hr hK hsupport hTV hrlim hMass

variable [SFinite μ] [μ.IsAddLeftInvariant]

/-- The derivative in an actual direction equals the convolution against
the corresponding actual derivative of the test function. -/
theorem fderiv_testConvolution_apply [CompleteSpace E] {φ : X → ℝ} {K : X → E}
    (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hK : Integrable K μ) (x v : X) :
    fderiv ℝ (testConvolution φ K μ) x v =
      testConvolution (fun z => fderiv ℝ φ z v) K μ x := by
  let B : E →L[ℝ] ℝ →L[ℝ] E :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
  have hd := hcompact.hasFDerivAt_convolution_right B hK.locallyIntegrable hφ x
  have he := congrArg (fun T : X →L[ℝ] E => T v) hd.fderiv
  rw [MeasureTheory.convolution_precompR_apply B hK.locallyIntegrable
    (hcompact.fderiv ℝ) (hφ.continuous_fderiv (by norm_num))] at he
  exact he

/-- For a compactly supported `C²` test, actual first directional
derivatives of the convolutions converge uniformly. -/
theorem tendstoUniformly_fderiv_testConvolution_apply [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {φ : X → ℝ} {K : ι → X → E}
    {r : ι → ℝ} {TV : ℝ} {M : E}
    (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ 2 φ)
    (hr : ∀ i, 0 ≤ r i) (hK : ∀ i, Integrable (K i) μ)
    (hsupport : ∀ i, ∀ᵐ y ∂μ, K i y ≠ 0 → ‖y‖ ≤ r i)
    (hTV : ∀ i, (∫ y, ‖K i y‖ ∂μ) ≤ TV)
    (hrlim : Tendsto r l (𝓝 0))
    (hMass : Tendsto (fun i => ∫ y, K i y ∂μ) l (𝓝 M)) (v : X) :
    TendstoUniformly (fun i x => fderiv ℝ (testConvolution φ (K i) μ) x v)
      (fun x => (fderiv ℝ φ x v) • M) l := by
  have hder : ContDiff ℝ 1 (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      (hφ.fderiv_right (by norm_num))
  have hc := tendstoUniformly_testConvolution_of_contDiff
    (hcompact.fderiv_apply ℝ v) hder hr hK hsupport hTV hrlim hMass
  have hid : (fun i x => fderiv ℝ (testConvolution φ (K i) μ) x v) =
      (fun i x => testConvolution (fun z => fderiv ℝ φ z v) (K i) μ x) := by
    funext i x
    exact fderiv_testConvolution_apply hcompact (hφ.of_le (by norm_num)) (hK i) x v
  rw [hid]
  exact hc

end Differentiation

section HigherDirectionalDerivatives

variable [NormedSpace ℝ X]

/-- Successive actual Fréchet derivatives evaluated on a list of fixed
directions.  The first list element is differentiated first.  On `ℝ²`, lists
of the two coordinate vectors give the usual ordered partial derivatives. -/
noncomputable def directionalWord {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : List X → (X → F) → X → F
  | [], f => f
  | v :: vs, f => directionalWord vs (fun x => fderiv ℝ f x v)

omit [BorelSpace X] [MeasurableSpace X] in
/-- Compact support is preserved under every such actual derivative. -/
theorem hasCompactSupport_directionalWord {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (hf : HasCompactSupport f) (vs : List X) :
    HasCompactSupport (directionalWord vs f) := by
  induction vs generalizing f with
  | nil => exact hf
  | cons v vs ih => exact ih (hf.fderiv_apply ℝ v)

omit [BorelSpace X] [MeasurableSpace X] in
/-- Smoothness is preserved under every fixed finite list of directions. -/
theorem contDiff_directionalWord {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (vs : List X) :
    ContDiff ℝ (⊤ : ℕ∞) (directionalWord vs f) := by
  induction vs generalizing f with
  | nil => exact hf
  | cons v vs ih =>
    exact ih ((ContinuousLinearMap.apply ℝ F v).contDiff.comp
      (hf.fderiv_right (by simp)))

omit [BorelSpace X] [MeasurableSpace X] in
/-- The limit functions have the expected actual derivatives. -/
theorem directionalWord_smul_const {φ : X → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (M : E) (vs : List X) :
    directionalWord vs (fun x => φ x • M) =
      fun x => directionalWord vs φ x • M := by
  induction vs generalizing φ with
  | nil => rfl
  | cons v vs ih =>
    simp only [directionalWord]
    have hd : (fun x => fderiv ℝ (fun z => φ z • M) x v) =
        (fun x => (fderiv ℝ φ x v) • M) := by
      funext x
      exact congrArg (fun T : X →L[ℝ] E => T v)
        (((hφ.differentiable (by simp) x).hasFDerivAt).smul_const M).fderiv
    rw [hd]
    exact ih ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      (hφ.fderiv_right (by simp)))

variable [SFinite μ] [μ.IsAddLeftInvariant]

/-- Actual successive directional derivatives commute with convolution.
Each induction step uses the proved differentiation-under-integral theorem. -/
theorem directionalWord_testConvolution [CompleteSpace E] {φ : X → ℝ} {K : X → E}
    (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hK : Integrable K μ) (vs : List X) :
    directionalWord vs (testConvolution φ K μ) =
      testConvolution (directionalWord vs φ) K μ := by
  induction vs generalizing φ with
  | nil => rfl
  | cons v vs ih =>
    simp only [directionalWord]
    have hd : (fun x => fderiv ℝ (testConvolution φ K μ) x v) =
        testConvolution (fun x => fderiv ℝ φ x v) K μ := by
      funext x
      exact fderiv_testConvolution_apply hcompact (hφ.of_le (by simp)) hK x v
    rw [hd]
    exact ih (hcompact.fderiv_apply ℝ v)
      ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
        (hφ.fderiv_right (by simp)))

/-- For a compactly supported smooth test, each actual finite-order
directional derivative of the convolution converges uniformly to the
corresponding derivative of the limit. -/
theorem tendstoUniformly_directionalWord_testConvolution [CompleteSpace E]
    {ι : Type*} {l : Filter ι} {φ : X → ℝ} {K : ι → X → E}
    {r : ι → ℝ} {TV : ℝ} {M : E}
    (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hr : ∀ i, 0 ≤ r i) (hK : ∀ i, Integrable (K i) μ)
    (hsupport : ∀ i, ∀ᵐ y ∂μ, K i y ≠ 0 → ‖y‖ ≤ r i)
    (hTV : ∀ i, (∫ y, ‖K i y‖ ∂μ) ≤ TV)
    (hrlim : Tendsto r l (𝓝 0))
    (hMass : Tendsto (fun i => ∫ y, K i y ∂μ) l (𝓝 M)) (vs : List X) :
    TendstoUniformly
      (fun i x => directionalWord vs (testConvolution φ (K i) μ) x)
      (directionalWord vs (fun x => φ x • M)) l := by
  have hd : (fun i x => directionalWord vs (testConvolution φ (K i) μ) x) =
      (fun i x => testConvolution (directionalWord vs φ) (K i) μ x) := by
    funext i
    exact directionalWord_testConvolution hcompact hφ (hK i) vs
  rw [hd, directionalWord_smul_const hφ M vs]
  exact tendstoUniformly_testConvolution_of_contDiff
    (hasCompactSupport_directionalWord hcompact vs)
    ((contDiff_directionalWord hφ vs).of_le (by simp))
    hr hK hsupport hTV hrlim hMass

/-- Simultaneous uniform convergence for any finite family of actual
directional derivatives.  This is a precise finite-derivative statement;
no unproved Sobolev embedding or Sobolev-norm estimate is included. -/
theorem tendstoUniformly_finite_directionalWords_testConvolution [CompleteSpace E]
    {ι D : Type*} [Finite D] {l : Filter ι} {φ : X → ℝ} {K : ι → X → E}
    {r : ι → ℝ} {TV : ℝ} {M : E}
    (hcompact : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hr : ∀ i, 0 ≤ r i) (hK : ∀ i, Integrable (K i) μ)
    (hsupport : ∀ i, ∀ᵐ y ∂μ, K i y ≠ 0 → ‖y‖ ≤ r i)
    (hTV : ∀ i, (∫ y, ‖K i y‖ ∂μ) ≤ TV)
    (hrlim : Tendsto r l (𝓝 0))
    (hMass : Tendsto (fun i => ∫ y, K i y ∂μ) l (𝓝 M))
    (directions : D → List X) :
    TendstoUniformly
      (fun i (p : D × X) => directionalWord (directions p.1)
        (testConvolution φ (K i) μ) p.2)
      (fun p => directionalWord (directions p.1) (fun x => φ x • M) p.2) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsingle : ∀ d, ∀ᶠ i in l, ∀ x,
      dist (directionalWord (directions d) (fun y => φ y • M) x)
        (directionalWord (directions d) (testConvolution φ (K i) μ) x) < ε := by
    intro d
    exact Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_directionalWord_testConvolution hcompact hφ hr hK
        hsupport hTV hrlim hMass (directions d)) ε hε
  filter_upwards [Filter.eventually_all.2 hsingle] with i hi p
  exact hi p.1 p.2

end HigherDirectionalDerivatives

end Concentration
end FlowAnalysis
