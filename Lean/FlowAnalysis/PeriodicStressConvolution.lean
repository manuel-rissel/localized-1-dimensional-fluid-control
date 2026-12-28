module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalStress

@[expose] public section

/-!
# Physical stress convolution as an integral of translated divergences

Convolution commutativity, actual compact-kernel differentiation, and the
proved locally finite periodization interchange identify every derivative
of the periodic convolution with a compactly weighted integral of translated
derivatives of the periodic kernel. The vector stress-divergence identity
then follows from actual integrability and linearity of Bochner integration.
-/

noncomputable section

namespace FlowAnalysis.PeriodicStressConvolution

open Set MeasureTheory Filter
open Concentration Periodization PeriodicConvolution PhysicalStress

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

/-- Commutativity of the actual scalar planar convolution, including the
change of variables in its Lebesgue integral. -/
theorem testConvolution_comm (φ K : Plane → ℝ) :
    testConvolution φ K volume = testConvolution K φ volume := by
  funext x
  change (∫ y, φ (x - y) * K y) = ∫ y, K (x - y) * φ y
  rw [← integral_sub_left_eq_self (fun y => φ (x - y) * K y) volume x]
  simp only [sub_sub_self, mul_comm]

/-- A compact scalar weight times any continuous translated vector field is
genuinely integrable on the plane. -/
theorem integrable_weighted_translate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Plane → ℝ} {u : Plane → E} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hu : Continuous u) (x : Plane) :
    Integrable (fun z => φ z • u (x - z)) :=
  (hφ.smul (hu.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hc.smul_right

/-- The derivative falls on the translated periodic kernel. All derivative
and periodization interchanges here have already been proved analytically. -/
theorem directionalWord_periodizedConvolution_eq_integral {L : ℝ} (hL : 0 < L)
    {φ K : Plane → ℝ} (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcK : HasCompactSupport K) (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (vs : List Plane) (x : Plane) :
    directionalWord vs (periodize L (testConvolution φ K volume)) x =
      ∫ z, φ z * directionalWord vs (periodize L K) (x - z) := by
  have hiφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hcφ
  rw [testConvolution_comm φ K,
    directionalWord_periodize hL (hasCompactSupport_testConvolution hcK hcφ)
      (contDiff_testConvolution hcK hK hiφ) vs,
    directionalWord_testConvolution hcK hK hiφ vs,
    periodize_testConvolution hL (hasCompactSupport_directionalWord hcK vs)
      (contDiff_directionalWord hK vs) hiφ hcφ,
    ← directionalWord_periodize hL hcK hK vs]
  unfold testConvolution
  simp only [smul_eq_mul, mul_comm]

theorem directional_periodizedConvolution_eq_integral {L : ℝ} (hL : 0 < L)
    {φ K : Plane → ℝ} (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcK : HasCompactSupport K) (hK : ContDiff ℝ (⊤ : ℕ∞) K) (d x : Plane) :
    directional (periodize L (testConvolution φ K volume)) d x =
      ∫ z, φ z * directional (periodize L K) d (x - z) :=
  directionalWord_periodizedConvolution_eq_integral hL hcφ hφ hcK hK [d] x

theorem integrable_weighted_periodic_derivative {L : ℝ} (hL : 0 < L)
    {φ K : Plane → ℝ} (hcφ : HasCompactSupport φ) (hφ : Continuous φ)
    (hcK : HasCompactSupport K) (hK : ContDiff ℝ (⊤ : ℕ∞) K) (d x : Plane) :
    Integrable (fun z => φ z * directional (periodize L K) d (x - z)) :=
  integrable_weighted_translate hφ hcφ
    (directional_contDiff (contDiff_periodize hL hcK hK) d).continuous x

/-- The actual periodized stress convolution is an actual vector-valued
integral of translated periodic stress divergences. -/
theorem stressDivergence_periodizedConvolution_eq_integral {L : ℝ} (hL : 0 < L)
    {φ : Plane → ℝ} {S : Entry → Plane → ℝ}
    (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcS : ∀ e, HasCompactSupport (S e))
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e)) (x : Plane) :
    stressDivergence (fun e => periodize L (testConvolution φ (S e) volume)) x =
      ∫ z, φ z • stressDivergence (fun e => periodize L (S e)) (x - z) := by
  have hi (e : Entry) (d : Plane) :=
    integrable_weighted_periodic_derivative hL hcφ hφ.continuous (hcS e) (hS e) d x
  have hfirst : Integrable (fun z => φ z *
      (directional (periodize L (S .nn)) (1, 0) (x - z) +
        directional (periodize L (S .ne)) (0, 1) (x - z))) := by
    simpa only [mul_add] using (hi .nn (1, 0)).fun_add (hi .ne (0, 1))
  have hsecond : Integrable (fun z => φ z *
      (directional (periodize L (S .ne)) (1, 0) (x - z) +
        directional (periodize L (S .ee)) (0, 1) (x - z))) := by
    simpa only [mul_add] using (hi .ne (1, 0)).fun_add (hi .ee (0, 1))
  change (_, _) = ∫ z, (φ z *
    (directional (periodize L (S .nn)) (1, 0) (x - z) +
      directional (periodize L (S .ne)) (0, 1) (x - z)), φ z *
    (directional (periodize L (S .ne)) (1, 0) (x - z) +
      directional (periodize L (S .ee)) (0, 1) (x - z)))
  rw [integral_pair hfirst hsecond]
  ext
  · change directional (periodize L (testConvolution φ (S .nn) volume)) (1, 0) x +
      directional (periodize L (testConvolution φ (S .ne) volume)) (0, 1) x = _
    rw [directional_periodizedConvolution_eq_integral hL hcφ hφ (hcS .nn) (hS .nn),
      directional_periodizedConvolution_eq_integral hL hcφ hφ (hcS .ne) (hS .ne)]
    simp_rw [mul_add]
    exact (integral_add (hi .nn (1, 0)) (hi .ne (0, 1))).symm
  · change directional (periodize L (testConvolution φ (S .ne) volume)) (1, 0) x +
      directional (periodize L (testConvolution φ (S .ee) volume)) (0, 1) x = _
    rw [directional_periodizedConvolution_eq_integral hL hcφ hφ (hcS .ne) (hS .ne),
      directional_periodizedConvolution_eq_integral hL hcφ hφ (hcS .ee) (hS .ee)]
    simp_rw [mul_add]
    exact (integral_add (hi .ne (1, 0)) (hi .ee (0, 1))).symm

/-- The fixed-parameter physical identity for the genuine lens kernel. No
packet margin is needed until identifying the kernel with periodic products. -/
theorem periodicLensDivergence_eq_integral (a : Circle) {L : ℝ} (hL : 0 < L)
    (R η : ℝ) {φ : Plane → ℝ} (hcφ : HasCompactSupport φ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Plane) :
    periodicLensDivergence a L R η φ x =
      ∫ z, φ z • stressDivergence
        (fun e => TorusConcentration.periodicKernel a L e R η) (x - z) :=
  stressDivergence_periodizedConvolution_eq_integral hL hcφ hφ
    (fun e => TorusConcentration.kernel_hasCompactSupport a e R η)
    (fun e => TorusConcentration.kernel_contDiff a e R η) x

end FlowAnalysis.PeriodicStressConvolution
