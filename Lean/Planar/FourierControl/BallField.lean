module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.Jet

/-! # Local solenoidal test fields in an arbitrarily small chart -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open LocalPointSpanning (streamField streamField_contDiff streamField_divergence
  streamField_hasCompactSupport streamField_tsupport_subset periodizeVector_eq_at_center
  support_bound_of_closedBall)
open LocalTorusForcing (toTorus toTorus_continuous)
open PhysicalMean (quotient)
open PeriodicVortices (periodizeVector periodizeVector_shift)
open GlobalVectorCalculus (planarCurl)
open PhysicalStress (directional)

/-- Localize the polynomial stream function and periodize it on the
square torus. The real core and the support estimates use the same centre. -/
theorem local_field (p : Plane) {r : ℝ} (hr : 0 < r) (hr' : 2*r < 1) :
    ∃ u : SmoothField, u ∈ solenoidalFields ∧
      tsupport (quotient u (smooth _) (periodic _)) ⊆ toTorus '' Metric.closedBall p r ∧
      planarCurl (B u) =ᶠ[𝓝 p] (fun _ => 6) := by
  let b : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ψ := fun x => b x * jet (x-p)
  have hψ : ContDiff ℝ ∞ ψ := by
    apply b.contDiff.mul
    unfold jet
    fun_prop
  have hψc : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  let f := streamField ψ
  have hf := streamField_contDiff hψ
  have hfc := streamField_hasCompactSupport hψc
  have hs : tsupport f ⊆ Metric.closedBall p r :=
    (streamField_tsupport_subset ψ).trans (tsupport_mul_subset_left.trans b.tsupport_eq.subset)
  let u : SmoothField := ⟨periodizeVector 1 f,
    LocalCoreTransport.periodizeVector_contDiff_of_compact zero_lt_one hfc hf,
    periodizeVector_shift 1 f⟩
  refine ⟨u,VortexTransport.divergence_periodizeVector_zero zero_lt_one hf
    (support_bound_of_closedBall hs) (streamField_divergence hψ),?_,?_⟩
  · apply closure_minimal _ ((isCompact_closedBall p r).image toTorus_continuous).isClosed
    intro q hq
    obtain ⟨x,rfl⟩ := LocalTorusForcing.toTorus_surjective q
    by_contra he
    have hv (n : Periodization.Lattice) : f (x + Periodization.shift 1 n) = 0 := by
      by_contra hn
      exact he ⟨_,hs (subset_tsupport _ hn),LocalTorusForcing.toTorus_shift x n⟩
    apply hq
    change periodizeVector 1 f x = 0
    simp [periodizeVector,Periodization.periodize,hv]
  · apply curl_jet_near
    have he : ψ =ᶠ[𝓝 p] fun x => jet (x-p) := by
      filter_upwards [b.eventuallyEq_one] with y hy
      simp [ψ,hy]
    filter_upwards [he.eventuallyEq_nhds,Metric.ball_mem_nhds p hr] with x hx hx'
    have hs' : tsupport f ⊆ Metric.closedBall x (2*r) := by
      intro y hy
      exact (dist_triangle y p x).trans (by
        have ha := Metric.mem_closedBall.mp (hs hy)
        have hb := Metric.mem_ball.mp hx'
        rw [dist_comm p x]
        linarith)
    have hv : u.val x = f x := periodizeVector_eq_at_center zero_lt_one hr' hs'
    rw [hv]
    simp only [f,streamField,directional,hx.fderiv_eq,fderiv_comp_sub]

end Planar.FourierControl
