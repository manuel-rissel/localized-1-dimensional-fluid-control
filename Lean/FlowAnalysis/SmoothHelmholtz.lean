module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicInverseLaplacian
public import FlowAnalysis.GlobalBackgroundForces

@[expose] public section

/-!
# A constructed smooth periodic Helmholtz decomposition

The scalar potential is the actual inverse negative Laplacian applied to
the actual divergence. Its mean is zero and its equation has the sign
`-Delta gamma = div H`. Hence adding its gradient gives the actual Leray
projection. The physical real potential is obtained by taking the real
part of this constructed complex quotient potential; differentiation
commutes with that operation by the chain rule.
-/

noncomputable section

namespace FlowAnalysis.SmoothHelmholtz

open MeasureTheory FourierLeray TorusFourier TorusSmooth TorusDerivatives
open TorusLaplacian TorusSolenoidal PeriodicInverseLaplacian TorusWeakDivergence
open SmoothSobolev TorusSobolev SobolevLens CoreTransportSobolev
open Periodization PeriodicStationarity PhysicalStress ViscousProfiles Concentration
open GlobalVectorCalculus GlobalBackgroundForces LocalTorusForcing
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Plane := ℝ × ℝ

theorem derivative_add (f g : SmoothScalar) (j : Fin 2) :
    derivative (TorusSmooth.add f g) j =
      TorusSmooth.add (derivative f j) (derivative g j) := by
  apply smoothScalar_eq_of_fourier_eq
  intro k
  simp only [mFourierCoeff_derivative, TorusSmooth.add_val, mFourierCoeff_add]
  ring

theorem divergenceScalar_add (u v : SmoothVector) :
    divergenceScalar (vectorAdd u v) =
      TorusSmooth.add (divergenceScalar u) (divergenceScalar v) := by
  unfold divergenceScalar vectorAdd
  rw [derivative_add, derivative_add]
  apply Subtype.ext
  ext q
  simp only [TorusSmooth.add_val, ContinuousMap.add_apply]
  ring

theorem divergenceScalar_gradient (f : SmoothScalar) :
    divergenceScalar (gradient f) = TorusSmooth.neg (negativeLaplacianScalar f) := by
  apply Subtype.ext
  simp [divergenceScalar, TorusWeakDivergence.gradient, negativeLaplacianScalar, derivativeWord]

theorem divergenceScalar_mean_zero (u : SmoothVector) : scalarMean (divergenceScalar u) = 0 := by
  rw [scalarMean_eq_fourier_zero, divergenceScalar_fourier]
  simp only [frequencyDivergence, Pi.zero_apply, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, mul_zero]

/-- The canonical zero-mean smooth quotient potential. -/
def helmholtzPotential (u : SmoothVector) : SmoothScalar :=
  inverseLaplacian (divergenceScalar u)

theorem helmholtzPotential_mean_zero (u : SmoothVector) :
    scalarMean (helmholtzPotential u) = 0 := inverseLaplacian_mean_zero _

theorem helmholtzPotential_fourier (u : SmoothVector) (k : Frequency) :
    UnitAddTorus.mFourierCoeff (helmholtzPotential u).val k =
      inverseSymbol k * (2 * (Real.pi : ℂ) * Complex.I) *
        frequencyDivergence k (fourier (vectorL2 u) k) := by
  rw [helmholtzPotential, inverseLaplacian_fourier, divergenceScalar_fourier]
  ring

theorem helmholtzPotential_equation (u : SmoothVector) :
    negativeLaplacianScalar (helmholtzPotential u) = divergenceScalar u :=
  negativeLaplacian_inverse_of_mean_zero _ (divergenceScalar_mean_zero u)

/-- An actual smooth quotient field, not just an L2 equivalence class. -/
def smoothLeray (u : SmoothVector) : SmoothVector :=
  vectorAdd u (gradient (helmholtzPotential u))

theorem smoothLeray_divergenceScalar (u : SmoothVector) :
    (divergenceScalar (smoothLeray u)).val = 0 := by
  rw [smoothLeray, divergenceScalar_add, divergenceScalar_gradient,
    helmholtzPotential_equation, TorusSmooth.add_val, TorusSmooth.neg_val, add_neg_cancel]

theorem smoothLeray_hasZeroDivergence (u : SmoothVector) : HasZeroDivergence (smoothLeray u) := by
  intro p
  change pullback (divergenceScalar (smoothLeray u)).val p = 0
  rw [smoothLeray_divergenceScalar]
  rfl

theorem leray_smoothLeray (u : SmoothVector) : leray (vectorL2 u) = vectorL2 (smoothLeray u) := by
  calc
    _ = leray (vectorL2 (smoothLeray u)) := by
      rw [smoothLeray, vectorL2_add, map_add]
      change _ = _ + leray (gradientL2 (helmholtzPotential u))
      rw [leray_gradient, add_zero]
    _ = _ := leray_vectorL2_of_divergence_zero _ (smoothLeray_hasZeroDivergence u)

theorem projection_smoothLeray (m : ℕ) (u : SmoothVector) :
    projection (m : ℝ) (ofSmoothVector m u) = ofSmoothVector m (smoothLeray u) :=
  Subtype.ext (leray_smoothLeray u)

/-- Taking the real part commutes with every actual directional word. -/
theorem directionalWord_re {f : Plane → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ds : List Plane) :
    directionalWord ds (fun p => (f p).re) = fun p => (directionalWord ds f p).re := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    have he : (fun p => fderiv ℝ (fun q => (f q).re) p d) =
        fun p => (fderiv ℝ f p d).re := by
      funext p
      have h := (Complex.reCLM.hasFDerivAt.comp p
        ((hf.differentiable (by simp) p).hasFDerivAt)).fderiv
      exact congrArg (fun A : Plane →L[ℝ] ℝ => A d) h
    simp only [directionalWord, he]
    exact ih ((ContinuousLinearMap.apply ℝ ℂ d).contDiff.comp
      (hf.fderiv_right (by simp)))

theorem negativeLaplacianScalar_real_pullback (f : SmoothScalar) (p : Plane) :
    scalarNegativeLaplacian (fun q => (pullback f.val q).re) p =
      (pullback (negativeLaplacianScalar f).val p).re := by
  have h₀ := congrFun (derivativeWord_pullback f [0, 0]) p
  have h₁ := congrFun (derivativeWord_pullback f [1, 1]) p
  simp only [List.map_cons, List.map_nil, DistributionAffine2D.coordinateDirection_zero,
    DistributionAffine2D.coordinateDirection_one] at h₀ h₁
  unfold scalarNegativeLaplacian
  rw [directionalWord_re f.property, directionalWord_re f.property]
  change -(_ + _) = (-((derivativeWord f [0, 0]).val (toTorus p) +
    (derivativeWord f [1, 1]).val (toTorus p))).re
  rw [Complex.neg_re, Complex.add_re]
  change -(_ + _) = -((pullback (derivativeWord f [0, 0]).val p).re +
    (pullback (derivativeWord f [1, 1]).val p).re)
  rw [h₀, h₁]

/-- The actual real periodic potential of a physical input. -/
def physicalPotential (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) : Plane → ℝ :=
  fun p => (pullback (helmholtzPotential (ofPeriodicPlanar H hH hp)).val p).re

theorem physicalPotential_contDiff (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalPotential H hH hp) :=
  Complex.reCLM.contDiff.comp (helmholtzPotential (ofPeriodicPlanar H hH hp)).property

theorem physicalPotential_periodic (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) (p : Plane) (n : Lattice) :
    physicalPotential H hH hp (p + shift 1 n) = physicalPotential H hH hp p :=
  congrArg Complex.re (pullback_shift _ p n)

theorem physicalPotential_equation (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) (p : Plane) :
    scalarNegativeLaplacian (physicalPotential H hH hp) p = divergence H p := by
  unfold physicalPotential
  rw [negativeLaplacianScalar_real_pullback,
    helmholtzPotential_equation, ofPeriodicPlanar_divergence, Complex.ofReal_re]

/-- The Haar mean of the real quotient representative of the physical
potential is zero. -/
theorem physicalPotential_mean_zero (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) :
    (∫ q : Torus, ((helmholtzPotential (ofPeriodicPlanar H hH hp)).val q).re) = 0 := by
  have hi : Integrable (helmholtzPotential (ofPeriodicPlanar H hH hp)).val :=
    (helmholtzPotential (ofPeriodicPlanar H hH hp)).val.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q : Torus, RCLike.re ((helmholtzPotential (ofPeriodicPlanar H hH hp)).val q)) = 0
  rw [integral_re hi]
  change (scalarMean (helmholtzPotential (ofPeriodicPlanar H hH hp))).re = 0
  rw [helmholtzPotential_mean_zero, Complex.zero_re]

def smoothLerayPhysical (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) : Plane → Plane :=
  fun p => H p + planarGradient (physicalPotential H hH hp) p

theorem smoothLerayPhysical_contDiff (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothLerayPhysical H hH hp) :=
  hH.add (planarGradient_contDiff (physicalPotential_contDiff H hH hp))

theorem smoothLerayPhysical_periodic (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) (p : Plane) (n : Lattice) :
    smoothLerayPhysical H hH hp (p + shift 1 n) = smoothLerayPhysical H hH hp p :=
  congrArg₂ (· + ·) (hp p n) (planarGradient_periodic (physicalPotential_periodic H hH hp) p n)

theorem divergence_planarGradient (f : Plane → ℝ) (p : Plane) :
    divergence (planarGradient f) p = -scalarNegativeLaplacian f p := by
  change _ + _ = -(-(_ + _))
  simp only [neg_neg]
  rfl

theorem smoothLerayPhysical_divergence (H : Plane → Plane) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hp : ∀ p n, H (p + shift 1 n) = H p) (p : Plane) :
    divergence (smoothLerayPhysical H hH hp) p = 0 := by
  unfold smoothLerayPhysical
  have hgrad := planarGradient_contDiff (physicalPotential_contDiff H hH hp)
  have hsum : divergence (fun q => H q + planarGradient (physicalPotential H hH hp) q) p =
      divergence H p + divergence (planarGradient (physicalPotential H hH hp)) p := by
    simp only [divergence, Prod.fst_add, Prod.snd_add,
      directional_add (hH.differentiable (by simp) p).fst
        (hgrad.differentiable (by simp) p).fst,
      directional_add (hH.differentiable (by simp) p).snd
        (hgrad.differentiable (by simp) p).snd]
    ring
  rw [hsum, divergence_planarGradient, physicalPotential_equation, add_neg_cancel]

/-- The constructed real smooth periodic field is the actual Sobolev
Leray projection, in every natural order. No decomposition is assumed. -/
theorem projection_planarSobolev (m : ℕ) (H : Plane → Plane)
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hp : ∀ p n, H (p + shift 1 n) = H p) :
    projection (m : ℝ) (planarSobolev m H hH hp) =
      planarSobolev m (smoothLerayPhysical H hH hp)
        (smoothLerayPhysical_contDiff H hH hp) (smoothLerayPhysical_periodic H hH hp) :=
  projection_eq_of_gradient_decomposition m _ H (physicalPotential H hH hp)
    (smoothLerayPhysical_contDiff H hH hp) hH (physicalPotential_contDiff H hH hp)
    (smoothLerayPhysical_periodic H hH hp) hp (physicalPotential_periodic H hH hp)
    (smoothLerayPhysical_divergence H hH hp) rfl

end FlowAnalysis.SmoothHelmholtz
