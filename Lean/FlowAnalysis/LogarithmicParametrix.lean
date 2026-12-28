module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.GreenHessianSingularity

@[expose] public section

/-!
# A compact logarithmic parametrix with a genuinely smooth residual

Multiplying the actual logarithm of Euclidean radius by a smooth cutoff
gives a compactly supported scalar singularity.  Its classical Laplacian
away from the origin extends by zero to a genuine smooth compactly
supported function: near the pole the cutoff is identically one and the
logarithm is harmonic.  No assertion about a distributional delta mass is
made here.
-/

noncomputable section

namespace FlowAnalysis.LogarithmicParametrix

open Set Filter
open scoped Topology
open Periodization PlanarHarmonic GreenHessianSingularity

theorem coordinateLaplacian_congr_germ {f g : Plane → ℝ} {p : Plane}
    (h : f =ᶠ[𝓝 p] g) : coordinateLaplacian f p = coordinateLaplacian g p := by
  have hd := (h.iteratedFDeriv ℝ 2).self_of_nhds
  simp only [coordinateLaplacian, hd]

theorem coordinateLaplacian_contDiffAt {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateLaplacian f) p := by
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ 2 f) p :=
    hf.iteratedFDeriv_right le_rfl
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Plane) ℝ
    ![(1, 0), (1, 0)]).contDiff.contDiffAt).comp p hd).add
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Plane) ℝ
      ![(0, 1), (0, 1)]).contDiff.contDiffAt).comp p hd)

theorem coordinateLaplacian_tsupport_subset (f : Plane → ℝ) :
    tsupport (coordinateLaplacian f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro p hp
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) 2
  intro hz
  exact hp (by simp [coordinateLaplacian, hz])

theorem coordinateLaplacian_logRadius {p : Plane} (hp : p ≠ 0) :
    coordinateLaplacian GreenLogarithm.logRadius p = 0 := by
  rw [coordinateLaplacian_eq_directional _ _ (logRadius_contDiffAt hp 2)]
  simp only [GreenLogarithm.fderiv_fderiv_logRadius hp, GreenLogarithm.dot,
    mul_zero, mul_one, add_zero, zero_add]
  have hq := (GreenLogarithm.squareRadius_pos hp).ne'
  field_simp
  dsimp [GreenLogarithm.squareRadius]
  ring

def truncatedLog (b : ContDiffBump (0 : Plane)) (p : Plane) : ℝ :=
  b p * GreenLogarithm.logRadius p

theorem truncatedLog_hasCompactSupport (b : ContDiffBump (0 : Plane)) :
    HasCompactSupport (truncatedLog b) := b.hasCompactSupport.mul_right

theorem truncatedLog_tsupport_subset (b : ContDiffBump (0 : Plane)) :
    tsupport (truncatedLog b) ⊆ Metric.closedBall (0 : Plane) b.rOut :=
  tsupport_mul_subset_left.trans b.tsupport_eq.subset

theorem truncatedLog_contDiffAt (b : ContDiffBump (0 : Plane))
    {p : Plane} (hp : p ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (truncatedLog b) p :=
  b.contDiff.contDiffAt.mul (logRadius_contDiffAt hp (⊤ : ℕ∞))

theorem truncatedLog_germ_log (b : ContDiffBump (0 : Plane))
    {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) b.rIn) :
    truncatedLog b =ᶠ[𝓝 p] GreenLogarithm.logRadius := by
  filter_upwards [b.eventuallyEq_one_of_mem_ball hp] with q hq
  simp [truncatedLog, hq]

def residual (b : ContDiffBump (0 : Plane)) (p : Plane) : ℝ :=
  if p = 0 then 0 else coordinateLaplacian (truncatedLog b) p

@[simp] theorem residual_zero (b : ContDiffBump (0 : Plane)) : residual b 0 = 0 := by
  simp [residual]

theorem residual_eq_laplacian (b : ContDiffBump (0 : Plane))
    {p : Plane} (hp : p ≠ 0) :
    residual b p = coordinateLaplacian (truncatedLog b) p := by
  simp [residual, hp]

theorem residual_eq_zero_on_inner_ball (b : ContDiffBump (0 : Plane))
    {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) b.rIn) : residual b p = 0 := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [residual_eq_laplacian b hp0,
      coordinateLaplacian_congr_germ (truncatedLog_germ_log b hp),
      coordinateLaplacian_logRadius hp0]

theorem residual_germ_zero (b : ContDiffBump (0 : Plane)) :
    residual b =ᶠ[𝓝 (0 : Plane)] 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) b.rIn_pos] with p hp
  exact residual_eq_zero_on_inner_ball b hp

theorem residual_contDiff (b : ContDiffBump (0 : Plane)) :
    ContDiff ℝ (⊤ : ℕ∞) (residual b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    exact contDiffAt_const.congr_of_eventuallyEq (residual_germ_zero b)
  · have heq : residual b =ᶠ[𝓝 p] coordinateLaplacian (truncatedLog b) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
      exact residual_eq_laplacian b hq
    exact (coordinateLaplacian_contDiffAt (truncatedLog_contDiffAt b hp)).congr_of_eventuallyEq heq

theorem residual_tsupport_subset (b : ContDiffBump (0 : Plane)) :
    tsupport (residual b) ⊆ tsupport (truncatedLog b) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  change residual b p ≠ 0 at hp
  have hp0 : p ≠ 0 := by intro h; exact hp (by simp [h])
  have hnon : coordinateLaplacian (truncatedLog b) p ≠ 0 := by
    simpa only [residual_eq_laplacian b hp0] using hp
  exact coordinateLaplacian_tsupport_subset _ (subset_tsupport _ hnon)

theorem residual_hasCompactSupport (b : ContDiffBump (0 : Plane)) :
    HasCompactSupport (residual b) :=
  (truncatedLog_hasCompactSupport b).of_isClosed_subset (isClosed_tsupport _)
    (residual_tsupport_subset b)

theorem residual_support_bound (b : ContDiffBump (0 : Plane)) :
    ∀ p, residual b p ≠ 0 → ‖p‖ ≤ b.rOut := by
  intro p hp
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    truncatedLog_tsupport_subset b (residual_tsupport_subset b (subset_tsupport _ hp))

theorem truncatedLog_support_bound (b : ContDiffBump (0 : Plane)) :
    ∀ p, truncatedLog b p ≠ 0 → ‖p‖ ≤ b.rOut := by
  intro p hp
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    truncatedLog_tsupport_subset b (subset_tsupport _ hp)

end FlowAnalysis.LogarithmicParametrix
