module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LogarithmicParametrix

@[expose] public section

/-!
# Periodization of compact singular functions away from their lattice poles

Only local regularity at the relevant translates is required.  A common
finite sum on a neighborhood justifies the genuine second derivatives.
In particular, the compact logarithmic parametrix periodizes to a smooth
function off the integer lattice, with the periodized smooth residual as
its actual classical Laplacian.
-/

noncomputable section

namespace FlowAnalysis.SingularPeriodization

open Set Filter
open scoped Topology
open Periodization PuncturedLattice PlanarHarmonic LogarithmicParametrix

theorem periodize_germ_activeIndices {L B : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ≤ B) (x : Plane) :
    periodize L f =ᶠ[𝓝 x]
      (fun p => ∑ n ∈ activeIndices hL B (‖x‖ + 1), f (p + shift L n)) := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with p hp
  apply periodize_eq_sum_of_support_bound hL hs
  have hdist : ‖p - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hp
  have hb := norm_add_le (p - x) x
  rw [sub_add_cancel] at hb
  linarith

theorem contDiffAt_periodize_of_translates {L : ℝ} (hL : 0 < L) {f : Plane → ℝ}
    (hc : HasCompactSupport f) {x : Plane} {n : WithTop ℕ∞}
    (hf : ∀ k : Lattice, ContDiffAt ℝ n f (x + shift L k)) :
    ContDiffAt ℝ n (periodize L f) x := by
  obtain ⟨B, hB⟩ := exists_support_bound hc
  apply ContDiffAt.congr_of_eventuallyEq _ (periodize_germ_activeIndices hL hB x)
  apply ContDiffAt.sum
  intro k _
  exact (hf k).comp x (contDiffAt_id.add contDiffAt_const)

theorem translate_ne_zero_of_offPoles {L : ℝ} {p : Plane}
    (hp : p ∈ offPoles L 0) (n : Lattice) : p + shift L n ≠ 0 := by
  intro hz
  apply hp
  refine ⟨-n, ?_⟩
  have hn : shift L (-n) = -shift L n := by ext <;> simp [shift]
  simpa only [zero_add, hn] using (eq_neg_of_add_eq_zero_left hz).symm

theorem coordinateLaplacian_translate (f : Plane → ℝ) (p a : Plane)
    (hf : ContDiffAt ℝ 2 f (p + a)) :
    coordinateLaplacian (fun q => f (q + a)) p = coordinateLaplacian f (p + a) := by
  have hf' : ContDiffAt ℝ 2 (fun q => f (q + a)) p :=
    hf.comp p (contDiffAt_id.add contDiffAt_const)
  rw [coordinateLaplacian_eq_directional _ _ hf',
    coordinateLaplacian_eq_directional _ _ hf]
  simp only [fderiv_comp_add_right]
  rw [fderiv_comp_add_right (f := fun q => fderiv ℝ f q (1, 0)) a,
    fderiv_comp_add_right (f := fun q => fderiv ℝ f q (0, 1)) a]

theorem coordinateLaplacian_sum {ι : Type*} (s : Finset ι) (f : ι → Plane → ℝ)
    (p : Plane) (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) p) :
    coordinateLaplacian (fun q => ∑ i ∈ s, f i q) p =
      ∑ i ∈ s, coordinateLaplacian (f i) p := by
  have hsum : iteratedFDeriv ℝ 2 (fun q => ∑ i ∈ s, f i q) p =
      ∑ i ∈ s, iteratedFDeriv ℝ 2 (f i) p := by
    have hfun : (fun q => ∑ i ∈ s, f i q) = ∑ i ∈ s, f i := by
      funext q
      simp only [Finset.sum_apply]
    rw [hfun]
    simpa only [iteratedFDerivWithin_univ] using
      iteratedFDerivWithin_sum_apply uniqueDiffOn_univ (Set.mem_univ p)
        (fun i hi => (hf i hi).contDiffWithinAt)
  simp only [coordinateLaplacian, hsum, sum_apply,
    Finset.sum_add_distrib]

/-- A genuine local equation survives periodization wherever all lifted
points are regular.  Both sides have an explicit common support bound. -/
theorem coordinateLaplacian_periodize_of_local_equation {L B : ℝ} (hL : 0 < L)
    {f g : Plane → ℝ} (hf : ∀ p, f p ≠ 0 → ‖p‖ ≤ B)
    (hg : ∀ p, g p ≠ 0 → ‖p‖ ≤ B) (x : Plane)
    (hreg : ∀ n : Lattice, ContDiffAt ℝ 2 f (x + shift L n))
    (heq : ∀ n : Lattice, coordinateLaplacian f (x + shift L n) = g (x + shift L n)) :
    coordinateLaplacian (periodize L f) x = periodize L g x := by
  rw [coordinateLaplacian_congr_germ (periodize_germ_activeIndices hL hf x)]
  rw [coordinateLaplacian_sum _ (fun n p => f (p + shift L n)) _ (fun n _ =>
    (hreg n).comp x (contDiffAt_id.add contDiffAt_const))]
  rw [periodize_eq_sum_of_support_bound hL hg (show ‖x‖ ≤ ‖x‖ + 1 by linarith)]
  apply Finset.sum_congr rfl
  intro n _
  rw [coordinateLaplacian_translate f x (shift L n) (hreg n), heq n]

theorem periodizedLog_contDiffOn {L : ℝ} (hL : 0 < L) (b : ContDiffBump (0 : Plane)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (periodize L (truncatedLog b)) (offPoles L 0) := by
  intro p hp
  exact (contDiffAt_periodize_of_translates hL (truncatedLog_hasCompactSupport b)
    (fun n => truncatedLog_contDiffAt b (translate_ne_zero_of_offPoles hp n))).contDiffWithinAt

theorem periodizedResidual_contDiff {L : ℝ} (hL : 0 < L)
    (b : ContDiffBump (0 : Plane)) :
    ContDiff ℝ (⊤ : ℕ∞) (periodize L (residual b)) :=
  contDiff_periodize hL (residual_hasCompactSupport b) (residual_contDiff b)

theorem periodizedLog_laplacian {L : ℝ} (hL : 0 < L) (b : ContDiffBump (0 : Plane))
    {p : Plane} (hp : p ∈ offPoles L 0) :
    coordinateLaplacian (periodize L (truncatedLog b)) p = periodize L (residual b) p := by
  apply coordinateLaplacian_periodize_of_local_equation hL
    (truncatedLog_support_bound b) (residual_support_bound b) p
  · intro n
    exact (truncatedLog_contDiffAt b (translate_ne_zero_of_offPoles hp n)).of_le (by norm_cast)
  · intro n
    exact (residual_eq_laplacian b (translate_ne_zero_of_offPoles hp n)).symm

/-- The scalar singularity is exactly the original logarithm on the
inner ball once the outer support has a full-period margin. -/
theorem periodizedLog_eq_log_on_inner_ball {L : ℝ} (hL : 0 < L)
    (b : ContDiffBump (0 : Plane)) (hmargin : b.rOut + b.rIn ≤ L)
    {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) b.rIn) :
    periodize L (truncatedLog b) p = GreenLogarithm.logRadius p := by
  have hnorm : ‖p‖ < b.rIn := by simpa only [Metric.mem_ball, dist_zero_right] using hp
  rw [periodize_eq_of_support_margin hL (truncatedLog_support_bound b) p (by linarith)]
  simp only [truncatedLog, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp), one_mul]

end FlowAnalysis.SingularPeriodization
