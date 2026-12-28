module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LogarithmicParametrix

@[expose] public section

/-!
# Removing the logarithmic pole with a cutoff

The complement of a cutoff is identically zero near the origin.  Multiplying
the logarithm by this complement therefore gives an actual globally smooth
function, even though the logarithm itself is singular.  Its classical
Laplacian is minus the already constructed compact residual.  This identity
will let the weak fundamental-solution equation pass to the compact
parametrix without manipulating derivatives of a singular product.
-/

noncomputable section

namespace FlowAnalysis.SmoothLogarithmicRemainder

open Set Filter MeasureTheory
open scoped Topology
open Periodization PlanarHarmonic LogarithmicParametrix

def regularPart (b : ContDiffBump (0 : Plane)) (p : Plane) : ℝ :=
  (1 - b p) * GreenLogarithm.logRadius p

theorem truncatedLog_add_regularPart (b : ContDiffBump (0 : Plane)) (p : Plane) :
    truncatedLog b p + regularPart b p = GreenLogarithm.logRadius p := by
  dsimp [truncatedLog, regularPart]
  ring

theorem regularPart_germ_zero (b : ContDiffBump (0 : Plane)) :
    regularPart b =ᶠ[𝓝 (0 : Plane)] 0 := by
  filter_upwards [b.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self b.rIn_pos)]
    with p hp
  simp [regularPart, hp]

theorem regularPart_contDiff (b : ContDiffBump (0 : Plane)) :
    ContDiff ℝ (⊤ : ℕ∞) (regularPart b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    exact contDiffAt_const.congr_of_eventuallyEq (regularPart_germ_zero b)
  · exact (contDiffAt_const.sub b.contDiff.contDiffAt).mul
      (GreenHessianSingularity.logRadius_contDiffAt hp (⊤ : ℕ∞))

theorem regularPart_laplacian (b : ContDiffBump (0 : Plane)) (p : Plane) :
    coordinateLaplacian (regularPart b) p = -residual b p := by
  by_cases hp : p = 0
  · subst p
    rw [coordinateLaplacian_congr_germ (regularPart_germ_zero b)]
    change coordinateLaplacian (fun _ : Plane => (0 : ℝ)) 0 = -residual b 0
    rw [coordinateLaplacian_eq_directional _ _ (contDiffAt_const (c := (0 : ℝ)))]
    simp
  · have heq : (fun q => truncatedLog b q + regularPart b q) =
        GreenLogarithm.logRadius := funext (truncatedLog_add_regularPart b)
    have hsum := GreenPotentialAnalytic.coordinateLaplacian_add
      ((truncatedLog_contDiffAt b hp).of_le (by norm_cast))
      ((regularPart_contDiff b).of_le (by norm_cast)).contDiffAt
    rw [heq, coordinateLaplacian_logRadius hp, ← residual_eq_laplacian b hp] at hsum
    linarith

theorem regularPart_mul_test_integrable (b : ContDiffBump (0 : Plane))
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => regularPart b p * φ p) :=
  ((regularPart_contDiff b).continuous.mul hφ).integrable_of_hasCompactSupport hc.mul_left

theorem residual_mul_test_integrable (b : ContDiffBump (0 : Plane))
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => residual b p * φ p) :=
  ((residual_contDiff b).continuous.mul hφ).integrable_of_hasCompactSupport hc.mul_left

end FlowAnalysis.SmoothLogarithmicRemainder
