module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PlanarHarmonic

@[expose] public section

/-!
# Analyticity of a genuine Green potential off its poles

An actual C2 scalar potential with constant Laplacian is real analytic:
subtract a quadratic particular solution, use the proved planar harmonic
theorem, and add the polynomial back.  Actual first and second derivatives
are then analytic.  Thus the Hessian-kernel analyticity used in the global
argument follows from the scalar Poisson equation, rather than being an
additional kernel hypothesis.
-/

noncomputable section

namespace FlowAnalysis.GreenPotentialAnalytic

open Set Filter
open scoped Topology
open Periodization PuncturedLattice PlanarHarmonic

def quadraticCorrector (c : ℝ) (p : Plane) : ℝ :=
  c / 4 * (p.1 ^ 2 + p.2 ^ 2)

theorem quadraticCorrector_contDiff (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (quadraticCorrector c) := by
  unfold quadraticCorrector
  fun_prop

theorem quadraticCorrector_analyticAt (c : ℝ) (p : Plane) :
    AnalyticAt ℝ (quadraticCorrector c) p :=
  analyticAt_const.mul ((analyticAt_fst.pow 2).add (analyticAt_snd.pow 2))

theorem fderiv_quadraticCorrector (c : ℝ) (p d : Plane) :
    fderiv ℝ (quadraticCorrector c) p d = c / 2 * (p.1 * d.1 + p.2 * d.2) := by
  have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)).const_mul (c / 4)
  change HasFDerivAt (quadraticCorrector c) _ p at hd
  rw [hd.fderiv]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

theorem coordinateLaplacian_quadraticCorrector (c : ℝ) (p : Plane) :
    coordinateLaplacian (quadraticCorrector c) p = c := by
  rw [coordinateLaplacian_eq_directional _ _
    ((quadraticCorrector_contDiff c).of_le
      (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by norm_cast)).contDiffAt]
  have h₁ : (fun q => fderiv ℝ (quadraticCorrector c) q (1, 0)) =
      (fun q : Plane => c / 2 * q.1) := by
    funext q
    simp [fderiv_quadraticCorrector]
  have h₂ : (fun q => fderiv ℝ (quadraticCorrector c) q (0, 1)) =
      (fun q : Plane => c / 2 * q.2) := by
    funext q
    simp [fderiv_quadraticCorrector]
  rw [h₁, h₂, ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (c / 2)).fderiv,
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (c / 2)).fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
  ring

theorem coordinateLaplacian_add {f g : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    coordinateLaplacian (fun q => f q + g q) p =
      coordinateLaplacian f p + coordinateLaplacian g p := by
  change coordinateLaplacian (f + g) p = _
  simp only [coordinateLaplacian, iteratedFDeriv_add_apply hf hg, add_apply]
  ring

theorem analyticOnNhd_of_constant_laplacian {D : Set Plane} (hD : IsOpen D)
    {G : Plane → ℝ} (hG : ContDiffOn ℝ 2 G D) (c : ℝ)
    (hpoisson : ∀ p ∈ D, coordinateLaplacian G p = c) :
    AnalyticOnNhd ℝ G D := by
  have hq := quadraticCorrector_contDiff (-c)
  have ha : AnalyticOnNhd ℝ (fun p => G p + quadraticCorrector (-c) p) D := by
    apply analyticOnNhd_of_coordinateLaplacian_zero hD
      (hG.add (hq.of_le
        (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by norm_cast)).contDiffOn)
    intro p hp
    rw [coordinateLaplacian_add (hG.contDiffAt (hD.mem_nhds hp))
      ((hq.of_le
        (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by norm_cast)).contDiffAt), hpoisson p hp,
      coordinateLaplacian_quadraticCorrector]
    ring
  intro p hp
  have h := (ha p hp).sub (quadraticCorrector_analyticAt (-c) p)
  convert h using 1
  funext q
  simp

def hessianColumn (G : Plane → ℝ) (p e : Plane) : Plane :=
  (fderiv ℝ (fun q => fderiv ℝ G q e) p (1, 0),
    fderiv ℝ (fun q => fderiv ℝ G q e) p (0, 1))

theorem hessianColumn_analyticOnNhd {D : Set Plane} {G : Plane → ℝ}
    (hG : AnalyticOnNhd ℝ G D) (e : Plane) :
    AnalyticOnNhd ℝ (fun p => hessianColumn G p e) D := by
  have hfirst := (ContinuousLinearMap.apply ℝ ℝ e).comp_analyticOnNhd hG.fderiv
  have hsecond := hfirst.fderiv
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)).comp_analyticOnNhd hsecond).prod
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : Plane)).comp_analyticOnNhd hsecond)

theorem hessianColumn_analyticOnNhd_offPoles {L : ℝ} (hL : L ≠ 0) (x : Plane)
    {G : Plane → ℝ} (hG : ContDiffOn ℝ 2 G (offPoles L x)) (c : ℝ)
    (hpoisson : ∀ p ∈ offPoles L x, coordinateLaplacian G p = c) (e : Plane) :
    AnalyticOnNhd ℝ (fun p => hessianColumn G p e) (offPoles L x) :=
  hessianColumn_analyticOnNhd
    (analyticOnNhd_of_constant_laplacian (offPoles_isOpen hL x) hG c hpoisson) e

/-- Each component of the actual Hessian is constant on the entire
punctured periodic domain if all localized zero-mean tests annihilate it. -/
theorem hessianColumn_constant_of_zero_mean_annihilator
    {L : ℝ} (hL : L ≠ 0) (x : Plane) {O : Set Plane}
    (hO : IsOpen O) (hne : O.Nonempty) (hOoff : O ⊆ offPoles L x)
    {G : Plane → ℝ} (hG : ContDiffOn ℝ 2 G (offPoles L x)) (c : ℝ)
    (hpoisson : ∀ p ∈ offPoles L x, coordinateLaplacian G p = c) (e : Plane)
    (hann₁ : ∀ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ → (∫ p, φ p) = 0 →
      (∫ p, φ p * (hessianColumn G p e).1) = 0)
    (hann₂ : ∀ φ : Plane → ℝ, ZeroMeanTests.IsTest O φ → (∫ p, φ p) = 0 →
      (∫ p, φ p * (hessianColumn G p e).2) = 0) :
    ∃ v : Plane, ∀ p ∈ offPoles L x, hessianColumn G p e = v := by
  have ha := hessianColumn_analyticOnNhd_offPoles hL x hG c hpoisson e
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_analyticOnNhd ha
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_analyticOnNhd ha
  obtain ⟨v₁, hv₁⟩ := ZeroMeanTests.analytic_constant_of_zero_mean_annihilator
    hO hne hOoff (offPoles_isPreconnected L x) h₁ hann₁
  obtain ⟨v₂, hv₂⟩ := ZeroMeanTests.analytic_constant_of_zero_mean_annihilator
    hO hne hOoff (offPoles_isPreconnected L x) h₂ hann₂
  exact ⟨(v₁, v₂), fun p hp => Prod.ext (hv₁ p hp) (hv₂ p hp)⟩

end FlowAnalysis.GreenPotentialAnalytic
