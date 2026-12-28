module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PlanarHarmonic
public import Mathlib.Analysis.Convolution

@[expose] public section

/-!
# Differentiating actual scalar convolutions

The left factor needs only local Lebesgue integrability.  The right factor
is an actual compactly supported smooth function.  Mathlib's convolution
theorems then give global smoothness and differentiation under the integral,
including the coordinate Laplacian.  These facts apply to singular Green
functions without assuming classical differentiability at their poles.
-/

noncomputable section

namespace FlowAnalysis.ScalarConvolution

open Set Filter MeasureTheory
open scoped Topology Convolution
open Periodization PlanarHarmonic

def convolve (f g : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, f y * g (x - y)

theorem convolve_eq_mathlib (f g : Plane → ℝ) :
    convolve f g = f ⋆[ContinuousLinearMap.mul ℝ ℝ] g := rfl

theorem convolve_integrable {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : Continuous g) (hc : HasCompactSupport g) (x : Plane) :
    Integrable (fun y => f y * g (x - y)) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hg x

theorem convolve_contDiff {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (convolve f g) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem directional_contDiff {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (d : Plane) : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ g p d) :=
  (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hg.fderiv_right (by simp))

theorem fderiv_convolve {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) (x d : Plane) :
    fderiv ℝ (convolve f g) x d = convolve f (fun p => fderiv ℝ g p d) x := by
  rw [convolve_eq_mathlib,
    (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
      (hg.of_le (by norm_cast)) x).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hc.fderiv ℝ)
    (hg.continuous_fderiv (by simp)) x d

theorem second_directional_convolve {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) (x d e : Plane) :
    fderiv ℝ (fun p => fderiv ℝ (convolve f g) p d) x e =
      convolve f (fun p => fderiv ℝ (fun q => fderiv ℝ g q d) p e) x := by
  have heq : (fun p => fderiv ℝ (convolve f g) p d) =
      convolve f (fun q => fderiv ℝ g q d) :=
    funext (fun p => fderiv_convolve hf hg hc p d)
  rw [heq]
  exact fderiv_convolve hf (directional_contDiff hg d) (hc.fderiv_apply ℝ d) x e

theorem coordinateLaplacian_convolve {f g : Plane → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) (x : Plane) :
    coordinateLaplacian (convolve f g) x = convolve f (coordinateLaplacian g) x := by
  rw [coordinateLaplacian_eq_directional _ _
    ((convolve_contDiff hf hg hc).of_le (by norm_cast)).contDiffAt,
    second_directional_convolve hf hg hc, second_directional_convolve hf hg hc]
  have hI (d : Plane) : Integrable (fun y => f y *
      fderiv ℝ (fun q => fderiv ℝ g q d) (x - y) d) :=
    convolve_integrable hf (directional_contDiff (directional_contDiff hg d) d).continuous
      ((hc.fderiv_apply ℝ d).fderiv_apply ℝ d) x
  simp only [convolve]
  rw [← integral_add (hI (1, 0)) (hI (0, 1))]
  apply integral_congr_ae
  filter_upwards with y
  rw [coordinateLaplacian_eq_directional _ _ (hg.of_le (by norm_cast)).contDiffAt]
  ring

theorem fderiv_reflected {g : Plane → ℝ} (hg : Differentiable ℝ g)
    (a p d : Plane) :
    fderiv ℝ (fun q => g (a - q)) p d = -fderiv ℝ g (a - p) d := by
  have h := (hg (a - p)).hasFDerivAt.comp p
    ((hasFDerivAt_const a p).sub (hasFDerivAt_id p))
  change HasFDerivAt (fun q => g (a - q)) _ p at h
  rw [h.fderiv]
  simp

theorem coordinateLaplacian_reflected {g : Plane → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a p : Plane) :
    coordinateLaplacian (fun q => g (a - q)) p = coordinateLaplacian g (a - p) := by
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun q => g (a - q)) :=
    hg.comp (contDiff_const.sub contDiff_id)
  rw [coordinateLaplacian_eq_directional _ _ (hcomp.of_le (by norm_cast)).contDiffAt,
    coordinateLaplacian_eq_directional _ _ (hg.of_le (by norm_cast)).contDiffAt]
  have hd (d : Plane) : (fun q => fderiv ℝ (fun z => g (a - z)) q d) =
      fun q => -fderiv ℝ g (a - q) d :=
    funext (fun q => fderiv_reflected (hg.differentiable (by simp)) a q d)
  rw [hd (1, 0), hd (0, 1)]
  simp only [fderiv_fun_neg, neg_apply,
    fderiv_reflected ((directional_contDiff hg _).differentiable (by simp)), neg_neg]

theorem convolve_periodic_left {f g : Plane → ℝ} {a : Plane}
    (hp : ∀ p, f (p + a) = f p) (x : Plane) :
    convolve f g (x + a) = convolve f g x := by
  rw [convolve, convolve, ← integral_add_right_eq_self
    (fun y => f y * g (x + a - y)) a]
  apply integral_congr_ae
  filter_upwards with y
  rw [hp]
  congr 1
  abel_nf

end FlowAnalysis.ScalarConvolution
