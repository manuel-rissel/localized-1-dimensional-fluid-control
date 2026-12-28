module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Periodic.Family

/-!
# Theorem 2.3 with the force order of the manuscript

The smooth force approximations converge in space-time L² and in normalized
order zero. The order-one model therefore applies to the original drive on
every subinterval. No regularity near the terminal time is assumed.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

/-- The one-profile orbit, local interactions and adjoint propagation
give all smooth zero-mean jumps in the H¹ phase, with the same time
threshold for a whole compact parameter family. -/
theorem order_one_last_jump (z : ℝ × ℝ) {b : ℝ} (hb : 0 < b) (hs : 10 * b < 1)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {f : ℝ → L2} (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (he : ForcedReach.FreeEndpoint 1 ν T f) :
    LastJump (ScalarForcing.field z hb) ν T f he := by
  intro K _ _ _ x V
  exact ScalarForcing.family ScalarForcing.local_recovery (m := 1) le_rfl hν hT
    (order_one_approx hf hr) he z hb hs x V

/-- For each admissible chart the same explicit three-vortex profile works
at every integer order, including r = 0, 1 with real space-time L² forcing. -/
theorem chart_hits {ω : Set Torus} (z : ℝ × ℝ) {b : ℝ} (hb : 0 < b)
    (hs : 10 * b < 1) (hl : ControlRegionGeometry.localizationSet z b ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω)
    {ν T ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hε : 0 < ε)
    {r k : ℕ} {f : ℝ → L2} (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    {x : L2} (hx : Velocity x) (v : V r)
    (hm : mean (forget r v.val) = mean x + (∫ t in (0:ℝ)..T, mean (f t)))
    (L : V r →L[ℝ] (Fin k → ℝ)) :
    Hits (ScalarForcing.field z hb) ν T ε f x v L := by
  by_cases h : 2 ≤ r
  · have h1 : 1 ≤ r := by omega
    have hforce : PrescribedForce r T f :=
      ⟨by simpa only [max_eq_right h, max_eq_right h1] using hf, hr⟩
    obtain ⟨α,hα,hc,ht,u,hu,hy⟩ := steer_chart z hb hs hl hν hT hε hforce hx v hm L
    exact ⟨α,hα,hc,ht,u,hu.1,hy⟩
  have h1 : r ≤ 1 := by omega
  rw [max_eq_left h1] at hf
  have hf₀ : MemL2Hs 0 T f := hf
  have hW := ScalarForcing.profile z hb hs hl
  have hj := order_one_last_jump z hb hs hν hT hf₀ hr (OrderOne.free_endpoint hν hf₀ hr)
  obtain ⟨s,hsol,hmean,hobs,hd⟩ :=
    smooth_same_observations v L (ε / 2 / period) (div_pos (half_pos hε) period_pos)
  refine hits_of_close h1 v (smoothVelocity 1 s hsol) L
    (by rw [lower_smooth]; exact hobs) (by rw [lower_smooth]; exact hd) ?_
  refine hits_of_last_jump hν hT (half_pos hε) hf₀ hr hW.2.2.2.2.1 hj hx _ ?_ _
  rw [smooth_underlying]
  exact hmean.trans hm

theorem all_orders_chart {ω : Set Torus} (z : ℝ × ℝ) {b : ℝ} (hb : 0 < b)
    (hs : 10 * b < 1) (hl : ControlRegionGeometry.localizationSet z b ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω) :
    AllOrders (ScalarForcing.field z hb) := by
  intro ν T ε hν hT hε r k _ f hf hr x hx v hm L
  exact chart_hits z hb hs hl hν hT hε hf hr hx v hm L

/-- The chart and profile are chosen before the viscosity, data, observation,
terminal time and approximation tolerance. -/
theorem theorem_2_3 {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) : Target ω := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' ω) := hω.preimage σ.continuous
  have hn : (σ ⁻¹' ω).Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨σ.symm p, by simpa only [mem_preimage, σ.apply_symm_apply] using hp⟩
  obtain ⟨z,b,hb,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hn
  exact ⟨ScalarForcing.field z hb, ScalarForcing.profile z hb hs hl, all_orders_chart z hb hs hl⟩

end Planar.Periodic
