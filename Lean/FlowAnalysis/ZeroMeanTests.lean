module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# The continuous kernel annihilator of localized zero-mean tests

This module proves the continuous-kernel step of the pointwise-spanning
argument using actual compactly supported smooth tests and actual Lebesgue
integrals. A normalized bump is constructed inside the open control set.
Subtracting a multiple of that bump reduces all tests to zero-mean tests;
Mathlib's fundamental lemma and continuity then force the kernel to be
constant. In fact connectedness of the control set is unnecessary here.
-/

namespace FlowAnalysis.ZeroMeanTests

open MeasureTheory Set Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

def IsTest (O : Set Plane) (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

theorem exists_normalized_test {O : Set Plane} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ ψ : Plane → ℝ, IsTest O ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∫ x, ψ x) = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let b : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩,
    b.nonneg_normed, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  intro y hy
  apply hball
  change dist y x < ε
  have : dist y x ≤ ε / 2 := hy
  linarith

theorem IsTest.integrable {O : Set Plane} {φ : Plane → ℝ} (hφ : IsTest O φ) :
    Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1

theorem IsTest.sub_smul {O : Set Plane} {φ ψ : Plane → ℝ}
    (hφ : IsTest O φ) (hψ : IsTest O ψ) (a : ℝ) :
    IsTest O (fun x => φ x - a * ψ x) := by
  refine ⟨hφ.1.sub (contDiff_const.mul hψ.1), hφ.2.1.sub hψ.2.1.mul_left, ?_⟩
  have hs : tsupport (fun x => φ x + (-a) * ψ x) ⊆ O :=
    (tsupport_add φ (fun x => (-a) * ψ x)).trans (union_subset hφ.2.2
      (tsupport_mul_subset_right.trans hψ.2.2))
  simpa only [neg_mul, ← sub_eq_add_neg] using hs

theorem adjusted_test_integral_zero {O : Set Plane} {φ ψ : Plane → ℝ}
    (hφ : IsTest O φ) (hψ : IsTest O ψ) (hψone : (∫ x, ψ x) = 1) :
    (∫ x, φ x - (∫ y, φ y) * ψ x) = 0 := by
  rw [integral_sub hφ.integrable (hψ.integrable.const_mul _),
    integral_const_mul, hψone, mul_one, sub_self]

theorem continuous_test_mul {O : Set Plane} (hO : IsOpen O) {K φ : Plane → ℝ}
    (hK : ContinuousOn K O) (hφ : IsTest O φ) :
    Continuous (fun x => φ x * K x) := by
  apply continuous_of_tsupport
  intro x hx
  exact hφ.1.continuous.continuousAt.mul
    (hK.continuousAt (hO.mem_nhds (hφ.2.2 (tsupport_mul_subset_left hx))))

theorem integrable_test_mul {O : Set Plane} (hO : IsOpen O) {K φ : Plane → ℝ}
    (hK : ContinuousOn K O) (hφ : IsTest O φ) :
    Integrable (fun x => φ x * K x) :=
  (continuous_test_mul hO hK hφ).integrable_of_hasCompactSupport hφ.2.1.mul_right

/-- Subtracting the normalized bump converts a zero-mean-test annihilator
into an explicit scalar multiple of the integral on every test. -/
theorem integral_test_mul_eq {O : Set Plane} (hO : IsOpen O) {K ψ : Plane → ℝ}
    (hK : ContinuousOn K O) (hψ : IsTest O ψ) (hψone : (∫ x, ψ x) = 1)
    (hann : ∀ φ : Plane → ℝ, IsTest O φ → (∫ x, φ x) = 0 →
      (∫ x, φ x * K x) = 0)
    {φ : Plane → ℝ} (hφ : IsTest O φ) :
    (∫ x, φ x * K x) = (∫ x, φ x) * (∫ x, ψ x * K x) := by
  have hz := hann (fun x => φ x - (∫ y, φ y) * ψ x)
    (hφ.sub_smul hψ _) (adjusted_test_integral_zero hφ hψ hψone)
  have heq : (fun x => (φ x - (∫ y, φ y) * ψ x) * K x) =
      (fun x => φ x * K x - (∫ y, φ y) * (ψ x * K x)) := by
    funext x
    ring
  rw [heq, integral_sub (integrable_test_mul hO hK hφ)
    ((integrable_test_mul hO hK hψ).const_mul _), integral_const_mul] at hz
  exact sub_eq_zero.mp hz

/-- The continuous kernel annihilating every localized zero-mean smooth test
is constant on the entire open set. Neither the constant nor constancy is
assumed. All integrability premises are derived from support and continuity. -/
theorem constant_of_zero_mean_annihilator {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) {K : Plane → ℝ}
    (hK : ContinuousOn K O)
    (hann : ∀ φ : Plane → ℝ, IsTest O φ → (∫ x, φ x) = 0 →
      (∫ x, φ x * K x) = 0) :
    ∃ c : ℝ, ∀ x ∈ O, K x = c := by
  obtain ⟨ψ, hψ, _, hψone⟩ := exists_normalized_test hO hne
  let c := ∫ x, ψ x * K x
  have hcont : ContinuousOn (fun x => K x - c) O := hK.sub continuousOn_const
  have hzero : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, φ x • (K x - c)) = 0 := by
    intro φ hφ hc hs
    have htest : IsTest O φ := ⟨hφ, hc, hs⟩
    have heq := integral_test_mul_eq hO hK hψ hψone hann htest
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (integrable_test_mul hO hK htest) (htest.integrable.mul_const c),
      integral_mul_const]
    dsimp [c] at *
    linarith
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hcont.locallyIntegrableOn hO.measurableSet) hzero
  have heq : EqOn (fun x => K x - c) (fun _ => 0) O :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hO.measurableSet).mpr hae) hO hcont continuousOn_const
  exact ⟨c, fun x hx => sub_eq_zero.mp (heq hx)⟩

/-- The identity theorem propagates the constant from the open control set
through any connected region of analyticity. -/
theorem analytic_constant_of_zero_mean_annihilator {O D : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) (hOD : O ⊆ D)
    (hD : IsPreconnected D) {K : Plane → ℝ} (hK : AnalyticOnNhd ℝ K D)
    (hann : ∀ φ : Plane → ℝ, IsTest O φ → (∫ x, φ x) = 0 →
      (∫ x, φ x * K x) = 0) :
    ∃ c : ℝ, ∀ x ∈ D, K x = c := by
  obtain ⟨c, hc⟩ := constant_of_zero_mean_annihilator hO hne
    (hK.continuousOn.mono hOD) hann
  obtain ⟨x, hx⟩ := hne
  have hevent : K =ᶠ[𝓝 x] (fun _ => c) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hc y hy
  exact ⟨c, fun y hy => hK.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hD (hOD hx) hevent hy⟩

end FlowAnalysis.ZeroMeanTests
