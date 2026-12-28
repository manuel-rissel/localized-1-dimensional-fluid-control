module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalStress
public import FlowAnalysis.SmoothSobolev

@[expose] public section

/-!
# Actual projected lens concentration in every integer Sobolev space

The smooth physical divergence of the actual periodized lens convolution is
descended to the quotient torus, embedded in the actual Fourier Sobolev
space, and acted on by the actual Leray projection.  Its convergence is
proved from the physical all-word concentration estimate.  In particular,
neither Sobolev membership nor projected-divergence convergence is a premise.
The period here is one; actual derivatives have the `2π i k` convention.
-/

noncomputable section

namespace FlowAnalysis.SobolevLens

open Filter Concentration PhysicalStress TorusSmooth SmoothSobolev
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- Descend an actual real smooth periodic planar vector field, component by
component, into the canonical smooth quotient-torus representation. -/
def ofPeriodicPlanar (u : Plane → Plane) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) : SmoothVector :=
  ![ofRealPeriodic (fun p => (u p).1) hu.fst (fun p n => congrArg Prod.fst (hp p n)),
    ofRealPeriodic (fun p => (u p).2) hu.snd (fun p n => congrArg Prod.snd (hp p n))]

@[simp] theorem ofPeriodicPlanar_pullback_first (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    pullback (ofPeriodicPlanar u hu hp 0).val = fun p => ((u p).1 : ℂ) := rfl

@[simp] theorem ofPeriodicPlanar_pullback_second (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) :
    pullback (ofPeriodicPlanar u hu hp 1).val = fun p => ((u p).2 : ℂ) := rfl

theorem directionalWord_complexify {f : Plane → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (vs : List Plane) :
    directionalWord vs (fun p => (f p : ℂ)) =
      fun p => ((directionalWord vs f p : ℝ) : ℂ) := by
  simpa only [Complex.real_smul, mul_one] using directionalWord_smul_const hf (1 : ℂ) vs

theorem tendstoUniformly_complexify {ι : Type*} {l : Filter ι}
    {F : ι → Plane → ℝ} {f : Plane → ℝ} (hlim : TendstoUniformly F f l) :
    TendstoUniformly (fun i p => (F i p : ℂ)) (fun p => (f p : ℂ)) l := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.uniformContinuous.comp_tendstoUniformly hlim

/-- A general real physical-to-Sobolev convergence bridge. -/
theorem tendsto_ofPeriodicPlanar (m : ℕ) {ι : Type*} {l : Filter ι}
    (U : ι → Plane → Plane) (u : Plane → Plane)
    (hU : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (U i)) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hUp : ∀ i p n, U i (p + Periodization.shift 1 n) = U i p)
    (hup : ∀ p n, u (p + Periodization.shift 1 n) = u p)
    (h₁ : ∀ vs, TendstoUniformly (fun i => directionalWord vs (fun p => (U i p).1))
      (directionalWord vs (fun p => (u p).1)) l)
    (h₂ : ∀ vs, TendstoUniformly (fun i => directionalWord vs (fun p => (U i p).2))
      (directionalWord vs (fun p => (u p).2)) l) :
    Tendsto (fun i => ofSmoothVector m (ofPeriodicPlanar (U i) (hU i) (hUp i))) l
      (𝓝 (ofSmoothVector m (ofPeriodicPlanar u hu hup))) := by
  apply tendsto_ofSmoothVector_of_all_derivatives
  intro j vs
  fin_cases j
  · change TendstoUniformly
      (fun i => directionalWord vs (fun p => ((U i p).1 : ℂ)))
      (directionalWord vs (fun p => ((u p).1 : ℂ))) l
    simp_rw [directionalWord_complexify (hU _).fst, directionalWord_complexify hu.fst]
    exact tendstoUniformly_complexify (h₁ vs)
  · change TendstoUniformly
      (fun i => directionalWord vs (fun p => ((U i p).2 : ℂ)))
      (directionalWord vs (fun p => ((u p).2 : ℂ))) l
    simp_rw [directionalWord_complexify (hU _).snd, directionalWord_complexify hu.snd]
    exact tendstoUniformly_complexify (h₂ vs)

def lensSmooth (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    SmoothVector :=
  ofPeriodicPlanar (periodicLensDivergence a 1 R η φ)
    (periodicLensDivergence_contDiff a zero_lt_one hR η hc hφ)
    (periodicLensDivergence_shift a 1 R η φ)

def limitSmooth (a : Circle) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : SmoothVector :=
  ofPeriodicPlanar (periodicLensDivergenceLimit a 1 φ)
    (periodicLensDivergenceLimit_contDiff a zero_lt_one hc hφ)
    (periodicLensDivergenceLimit_shift a 1 φ)

def lensSobolev (m : ℕ) (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    TorusSobolev.Sobolev (m : ℝ) := ofSmoothVector m (lensSmooth a hR η hc hφ)

def limitSobolev (m : ℕ) (a : Circle) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    TorusSobolev.Sobolev (m : ℝ) := ofSmoothVector m (limitSmooth a hc hφ)

def projectedLens (m : ℕ) (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    TorusSobolev.Sobolev (m : ℝ) :=
  TorusSobolev.projection (m : ℝ) (lensSobolev m a hR η hc hφ)

def projectedLimit (m : ℕ) (a : Circle) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    TorusSobolev.Sobolev (m : ℝ) :=
  TorusSobolev.projection (m : ℝ) (limitSobolev m a hc hφ)

@[simp] theorem lensSobolev_underlying (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (lensSobolev m a hR η hc hφ).1 = vectorL2 (lensSmooth a hR η hc hφ) := rfl

@[simp] theorem projectedLens_underlying (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) (η : ℝ) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (projectedLens m a hR η hc hφ).1 =
      TorusFourier.leray (vectorL2 (lensSmooth a hR η hc hφ)) := rfl

/-- The actual lens-stress divergence converges in the norm topology of
every nonnegative integer Fourier Sobolev space on the quotient torus. -/
theorem tendsto_lensSobolev (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Tendsto (fun i => lensSobolev m a hR (η i) hc hφ) l
      (𝓝 (limitSobolev m a hc hφ)) :=
  tendsto_ofPeriodicPlanar m _ _
    (fun i => periodicLensDivergence_contDiff a zero_lt_one hR (η i) hc hφ)
    (periodicLensDivergenceLimit_contDiff a zero_lt_one hc hφ)
    (fun i => periodicLensDivergence_shift a 1 R (η i) φ)
    (periodicLensDivergenceLimit_shift a 1 φ)
    (tendstoUniformly_lensDivergence_first a zero_lt_one hR hadmissible hηlim hc hφ)
    (tendstoUniformly_lensDivergence_second a zero_lt_one hR hadmissible hηlim hc hφ)

/-- Actual projected-divergence concentration.  Continuity of the already
constructed Leray operator transports the proved Sobolev convergence. -/
theorem tendsto_projectedLens (m : ℕ) (a : Circle) {R : ℝ}
    (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Tendsto (fun i => projectedLens m a hR (η i) hc hφ) l
      (𝓝 (projectedLimit m a hc hφ)) :=
  (TorusSobolev.projection (m : ℝ)).continuous.continuousAt.tendsto.comp
    (tendsto_lensSobolev m a hR hadmissible hηlim hc hφ)

end FlowAnalysis.SobolevLens
