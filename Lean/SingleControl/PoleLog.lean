module
public import SingleControl.PoleData
public import FlowAnalysis.PeriodizedLogarithmicDistribution

/-! # The singular logarithm and smooth regularizations away from a pole -/

@[expose] public noncomputable section
namespace SingleControl.Pole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl FlowAnalysis.PlanarHarmonic
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {z : Plane}

open FlowAnalysis.GreenLogarithm (logRadius squareRadius squareRadius_pos logRadius_eq_log_sqrt)
open FlowAnalysis.LogarithmicParametrix (coordinateLaplacian_logRadius truncatedLog
  truncatedLog_support_bound residual residual_support_bound)
open FlowAnalysis.SmoothLogarithmicRemainder (regularPart regularPart_contDiff regularPart_laplacian
  truncatedLog_add_regularPart)
open FlowAnalysis.PeriodizedLogarithmicDistribution (coordinateLaplacian_sub_right)

theorem lap_sub {f g : Plane → ℝ} {x : Plane} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) :
    coordinateLaplacian (f - g) x = coordinateLaplacian f x - coordinateLaplacian g x := by
  have h := FlowAnalysis.GreenPotentialAnalytic.coordinateLaplacian_add
    ((hf.sub hg).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) (hg.of_le (by simp))
  rw [show (fun y => f y-g y + g y) = f by ext; simp] at h
  exact (eq_sub_iff_add_eq.mpr h.symm)

theorem harmonic_eq {U : Switched.Stream} (hu : U.Harmonic Ω) {x : Plane} (hx : x ∈ Ω) :
    coordinateLaplacian U.ψ x = 0 := by
  simp only [coordinateLaplacian,iteratedFDeriv_two_apply]
  exact hu x hx

def kernel (z x : Plane) : ℝ := logRadius (x-z)

theorem kernel_smooth {x : Plane} (hx : x ≠ z) : ContDiffAt ℝ ∞ (kernel z) x :=
  (FlowAnalysis.GreenHessianSingularity.logRadius_contDiffAt (sub_ne_zero.mpr hx) ∞).comp x
    (contDiffAt_id.sub contDiffAt_const)

theorem kernel_lap {x : Plane} (hx : x ≠ z) : coordinateLaplacian (kernel z) x = 0 :=
  (coordinateLaplacian_sub_right logRadius z x).trans (coordinateLaplacian_logRadius
    (sub_ne_zero.mpr hx))

theorem kernel_limit (z : Plane) : Tendsto (kernel z) (𝓝[≠] z) atBot := by
  let f := fun x : Plane => Real.sqrt (squareRadius (x-z))
  have hc : Continuous f := by unfold f squareRadius; fun_prop
  have hf : Tendsto f (𝓝[≠] z) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have he : f z = 0 := by simp [f,squareRadius]
      exact he ▸ (hc.tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos_of_pos (squareRadius_pos (sub_ne_zero.mpr hx))
  exact (Real.tendsto_log_nhdsGT_zero.comp hf).congr (fun x =>
    (logRadius_eq_log_sqrt (x-z)).symm)

def regular (z : Plane) (b : ContDiffBump (0 : Plane)) (x : Plane) := regularPart b (x-z)

theorem regular_smooth (z : Plane) (b : ContDiffBump (0 : Plane)) :
    ContDiff ℝ ∞ (regular z b) :=
  (regularPart_contDiff b).comp (contDiff_id.sub contDiff_const)

theorem regular_lap (z : Plane) (b : ContDiffBump (0 : Plane)) (x : Plane) :
    coordinateLaplacian (regular z b) x = -residual b (x-z) :=
  (coordinateLaplacian_sub_right (regularPart b) z x).trans (regularPart_laplacian b _)

theorem regular_agrees (z : Plane) (b : ContDiffBump (0 : Plane)) :
    EqOn (regular z b) (kernel z) (Metric.closedBall z b.rOut)ᶜ := by
  intro x hx
  have ht : truncatedLog b (x-z) = 0 := by
    by_contra hn
    exact hx (by rw [Metric.mem_closedBall,dist_eq_norm]; exact truncatedLog_support_bound b _ hn)
  have he := truncatedLog_add_regularPart b (x-z)
  rw [ht,zero_add] at he
  exact he

theorem bump_inside {U : Set Plane} (hU : U ∈ 𝓝 z) :
    ∃ b : ContDiffBump (0 : Plane), Metric.closedBall z b.rOut ⊆ U := by
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact ⟨⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩,h⟩

theorem regularize (u : Switched.Stream) (z : Plane) {U : Set Plane} (hU : U ∈ 𝓝 z) :
    ∃ H : Plane → ℝ, ContDiff ℝ ∞ H ∧ EqOn H (u.ψ - kernel z) Uᶜ := by
  obtain ⟨b,hb⟩ := bump_inside hU
  exact ⟨u.ψ - regular z b,u.smooth.sub (regular_smooth z b),fun _ hx =>
    congrArg (u.ψ _ - ·) (regular_agrees z b (mt (@hb _) hx))⟩

end SingleControl.Pole
