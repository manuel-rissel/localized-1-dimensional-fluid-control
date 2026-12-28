module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointScalar
public import FlowAnalysis.PlanarHarmonic

/-! # Real analyticity of the Biot–Savart velocity away from the source

The vorticity of the normalized velocity differs from the input by its
mean. It is therefore constant wherever the input vanishes, including
when the input itself has nonzero mean.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set Filter FlowAnalysis RealSmoothSobolev AdjointScalar GlobalVectorCalculus
open PhysicalStress PeriodicStationarity ViscousProfiles PlanarHarmonic
open scoped Topology

private theorem analytic_component {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    {g : (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hz : ∀ p ∈ U, scalarNegativeLaplacian g p = 0) : AnalyticOnNhd ℝ g U := by
  have h₂ : ContDiff ℝ 2 g := contDiff_infty.mp hg 2
  apply analyticOnNhd_of_coordinateLaplacian_zero ho h₂.contDiffOn
  intro p hp
  rw [coordinateLaplacian_eq_directional _ _ h₂.contDiffAt]
  exact neg_eq_zero.mp (hz p hp)

theorem analytic_velocity (f : scalars) {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (hz : ∀ p ∈ U, (f : (ℝ × ℝ) → ℝ) p = 0) :
    AnalyticOnNhd ℝ (velocity f : (ℝ × ℝ) → (ℝ × ℝ)) U := by
  have h (p : ℝ × ℝ) (hp : p ∈ U) : negativeLaplacian (velocity f) p = 0 := by
    have hd : divergence (velocity f) = fun _ => 0 := funext (velocity_div f)
    have hc : planarCurl (velocity f) =ᶠ[𝓝 p] fun _ => -mean f := by
      filter_upwards [ho.mem_nhds hp] with q hq
      rw [← curl_apply,curl_velocity,hz q hq,zero_sub]
    have hv := negativeLaplacian_add_gradient_divergence (smooth (velocity f)) p
    rw [hd] at hv
    simpa [planarGradient,hc.fderiv_eq,quarterTurn] using hv
  exact (analytic_component ho (smooth (velocity f)).fst (fun p hp => congrArg Prod.fst (h p hp))).prod
    (analytic_component ho (smooth (velocity f)).snd (fun p hp => congrArg Prod.snd (h p hp)))

end ControlFoundations.ScalarForcing
