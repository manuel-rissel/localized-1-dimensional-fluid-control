module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PuncturedLattice
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section

/-!
# Actual planar harmonicity and analytic continuation

The physical plane has the product maximum norm in this project.  The
two coordinate second derivatives are nevertheless the Euclidean
Laplacian.  We prove this by the continuous linear equivalence with the
complex plane and the transformation rule for actual iterated Frechet
derivatives.  Mathlib's two-dimensional harmonic-to-analytic theorem
then applies with all its local regularity hypotheses checked.
-/

noncomputable section

namespace FlowAnalysis.PlanarHarmonic

open Set Filter InnerProductSpace Laplacian
open scoped Topology
open Periodization PuncturedLattice

def coordinateLaplacian (f : Plane → ℝ) (p : Plane) : ℝ :=
  iteratedFDeriv ℝ 2 f p ![(1, 0), (1, 0)] +
    iteratedFDeriv ℝ 2 f p ![(0, 1), (0, 1)]

/-- Coordinate change of the genuine second derivative; invertibility
of the coordinate map makes this identity valid without a global
smoothness assumption at the pole. -/
theorem complex_pullback_laplacian (f : Plane → ℝ) (z : ℂ) :
    laplacian (f ∘ Complex.equivRealProdCLM) z =
      coordinateLaplacian f (Complex.equivRealProdCLM z) := by
  have hc : iteratedFDeriv ℝ 2 (f ∘ Complex.equivRealProdCLM) z =
      (iteratedFDeriv ℝ 2 f (Complex.equivRealProdCLM z)).compContinuousLinearMap
        (fun _ => Complex.equivRealProdCLM.toContinuousLinearMap) := by
    simpa only [Set.preimage_univ, iteratedFDerivWithin_univ] using
      Complex.equivRealProdCLM.iteratedFDerivWithin_comp_right f
        uniqueDiffOn_univ (Set.mem_univ _) 2
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [hc]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, coordinateLaplacian]
  congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl

theorem coordinateLaplacian_eq_directional (f : Plane → ℝ) (p : Plane)
    (hf : ContDiffAt ℝ 2 f p) :
    coordinateLaplacian f p =
      fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const ((1, 0) : Plane)),
    fderiv_clm_apply hd (differentiableAt_const ((0, 1) : Plane))]
  simp [coordinateLaplacian, iteratedFDeriv_two_apply]

/-- Actual C2 regularity and a vanishing coordinate Laplacian in a
neighborhood imply real analyticity on the physical plane. -/
theorem analyticAt_of_coordinateLaplacian_zero {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f p)
    (hzero : coordinateLaplacian f =ᶠ[𝓝 p] 0) : AnalyticAt ℝ f p := by
  let e : ℂ ≃L[ℝ] Plane := Complex.equivRealProdCLM
  have hC : ContDiffAt ℝ 2 (f ∘ e) (e.symm p) := by
    apply ContDiffAt.comp (e.symm p)
    · simpa using hf
    · exact e.contDiff.contDiffAt
  have hH : HarmonicAt (f ∘ e) (e.symm p) := by
    refine ⟨hC, ?_⟩
    have ht : Tendsto e (𝓝 (e.symm p)) (𝓝 p) := by
      simpa using e.continuousAt.tendsto (x := e.symm p)
    filter_upwards [ht.eventually hzero] with z hz
    change laplacian (f ∘ Complex.equivRealProdCLM) z = 0
    rw [complex_pullback_laplacian]
    exact hz
  have ha := (HarmonicAt.analyticAt hH).comp (e.symm.toContinuousLinearMap.analyticAt p)
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using ha

theorem analyticOnNhd_of_coordinateLaplacian_zero {D : Set Plane} (hD : IsOpen D)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hzero : ∀ p ∈ D, coordinateLaplacian f p = 0) : AnalyticOnNhd ℝ f D := by
  intro p hp
  apply analyticAt_of_coordinateLaplacian_zero (hf.contDiffAt (hD.mem_nhds hp))
  filter_upwards [hD.mem_nhds hp] with q hq
  exact hzero q hq

/-- On the actual punctured periodic domain, local zero Laplacian and
C2 regularity replace a supplied analyticity premise. -/
theorem analyticOnNhd_offPoles {L : ℝ} (hL : L ≠ 0) (x : Plane)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f (offPoles L x))
    (hzero : ∀ p ∈ offPoles L x, coordinateLaplacian f p = 0) :
    AnalyticOnNhd ℝ f (offPoles L x) :=
  analyticOnNhd_of_coordinateLaplacian_zero (offPoles_isOpen hL x) hf hzero

theorem constant_of_harmonic_zero_mean_annihilator
    {L : ℝ} (hL : L ≠ 0) (x : Plane) {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) (hOoff : O ⊆ offPoles L x)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f (offPoles L x))
    (hzero : ∀ p ∈ offPoles L x, coordinateLaplacian f p = 0)
    (hann : ∀ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ → (∫ p, φ p) = 0 →
      (∫ p, φ p * f p) = 0) :
    ∃ c : ℝ, ∀ p ∈ offPoles L x, f p = c :=
  ZeroMeanTests.analytic_constant_of_zero_mean_annihilator hO hne hOoff
    (offPoles_isPreconnected L x) (analyticOnNhd_offPoles hL x hf hzero) hann

/-- The localized test detects a genuine harmonic kernel with the
specified logarithmic Hessian singularity.  Periodic-domain geometry
and harmonic-to-analytic continuation are proved here.  Construction
of the Green kernel and its local decomposition remains a separate input. -/
theorem exists_zero_mean_test_detecting_harmonic_periodic_kernel
    {L : ℝ} (hL : 0 < L) {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) (hOoff : O ⊆ offPoles L 0)
    {K : Plane → Plane}
    (hK₁ : ContDiffOn ℝ 2 (fun p => (K p).1) (offPoles L 0))
    (hK₂ : ContDiffOn ℝ 2 (fun p => (K p).2) (offPoles L 0))
    (hzero₁ : ∀ p ∈ offPoles L 0, coordinateLaplacian (fun q => (K q).1) p = 0)
    (hzero₂ : ∀ p ∈ offPoles L 0, coordinateLaplacian (fun q => (K q).2) p = 0)
    {e : Plane} (he : e ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {R : Plane → Plane} (hR : ContinuousAt R (0 : Plane))
    (hmodel : ∀ᶠ p in 𝓝[≠] (0 : Plane),
      K p = a • GreenLogarithm.hessianColumn p e + R p) :
    ∃ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ ∧ (∫ p, φ p) = 0 ∧
      ((∫ p, φ p * (K p).1) ≠ 0 ∨ (∫ p, φ p * (K p).2) ≠ 0) :=
  exists_zero_mean_test_detecting_periodic_kernel hL hO hne hOoff
    (analyticOnNhd_offPoles hL.ne' 0 hK₁ hzero₁)
    (analyticOnNhd_offPoles hL.ne' 0 hK₂ hzero₂) he ha hR hmodel

end FlowAnalysis.PlanarHarmonic
