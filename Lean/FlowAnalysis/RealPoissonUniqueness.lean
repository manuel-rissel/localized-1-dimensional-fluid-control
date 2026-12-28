module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ParametricHaarMean

@[expose] public section

/-!
# Uniqueness of real periodic Poisson solutions with fixed Haar mean

The real physical equation is identified with the genuine complex quotient
Laplacian.  Fourier uniqueness of the zero-mean Poisson solver therefore
applies to the actual planar functions, not just to equivalence classes.
-/

noncomputable section

namespace FlowAnalysis.RealPoissonUniqueness

open Set MeasureTheory Periodization TorusSmooth LocalTorusForcing
open PeriodicInverseLaplacian RealPeriodicPoisson ParametricHaarMean
open ViscousProfiles SobolevLens Concentration PlanarHarmonic

abbrev Plane := ℝ × ℝ

theorem negativeLaplacianScalar_ofRealPeriodic (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ p n, f (p + shift 1 n) = f p) :
    negativeLaplacianScalar (ofRealPeriodic f hf hp) =
      ofRealPeriodic (scalarNegativeLaplacian f) (scalarNegativeLaplacian_contDiff hf)
        (scalarNegativeLaplacian_periodic hp) := by
  apply Subtype.ext
  ext q
  obtain ⟨p, rfl⟩ := toTorus_surjective q
  change -(directionalWord [(1, 0), (1, 0)] (fun q => (f q : ℂ)) p +
      directionalWord [(0, 1), (0, 1)] (fun q => (f q : ℂ)) p) =
    (scalarNegativeLaplacian f p : ℂ)
  rw [directionalWord_complexify hf, directionalWord_complexify hf]
  simp only [scalarNegativeLaplacian, Complex.ofReal_neg, Complex.ofReal_add]

theorem eq_of_mean_zero_negativeLaplacian (f g : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfp : ∀ p n, f (p + shift 1 n) = f p) (hgp : ∀ p n, g (p + shift 1 n) = g p)
    (hfm : realMean f hf hfp = 0) (hgm : realMean g hg hgp = 0)
    (he : scalarNegativeLaplacian f = scalarNegativeLaplacian g) : f = g := by
  have hq : ofRealPeriodic f hf hfp = ofRealPeriodic g hg hgp := by
    apply negativeLaplacian_injective_on_mean_zero
    · rw [scalarMean_ofRealPeriodic, hfm, Complex.ofReal_zero]
    · rw [scalarMean_ofRealPeriodic, hgm, Complex.ofReal_zero]
    · rw [negativeLaplacianScalar_ofRealPeriodic, negativeLaplacianScalar_ofRealPeriodic]
      apply Subtype.ext
      ext q
      obtain ⟨p, rfl⟩ := toTorus_surjective q
      exact congrArg Complex.ofReal (congrFun he p)
  funext p
  have h := congrArg (fun f : SmoothScalar => f.val (toTorus p)) hq
  exact Complex.ofReal_injective h

theorem scalarNegativeLaplacian_eq_neg_coordinate (f : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Plane) :
    scalarNegativeLaplacian f p = -coordinateLaplacian f p := by
  rw [coordinateLaplacian_eq_directional _ _ ((contDiff_infty.mp hf) 2).contDiffAt]
  rfl

theorem eq_of_mean_zero_coordinateLaplacian (f g : Plane → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfp : ∀ p n, f (p + shift 1 n) = f p) (hgp : ∀ p n, g (p + shift 1 n) = g p)
    (hfm : realMean f hf hfp = 0) (hgm : realMean g hg hgp = 0)
    (he : coordinateLaplacian f = coordinateLaplacian g) : f = g := by
  apply eq_of_mean_zero_negativeLaplacian f g hf hg hfp hgp hfm hgm
  funext p
  rw [scalarNegativeLaplacian_eq_neg_coordinate f hf,
    scalarNegativeLaplacian_eq_neg_coordinate g hg, he]

end FlowAnalysis.RealPoissonUniqueness
