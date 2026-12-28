module
public import SingleControl.PoleBoundary

/-! # A Dirichlet Green function with logarithmic pole at any interior point -/

@[expose] public noncomputable section
namespace SingleControl.Pole
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl FlowAnalysis.PlanarHarmonic
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {z : Plane}

open SingleControl.Separate
open FlowAnalysis.LogarithmicParametrix (residual)

variable {b : ContDiffBump (0 : Plane)}

theorem wall_germ (dom : Domain Ω Γ) (hb : Metric.closedBall z b.rOut ⊆ Ω)
    {x : Plane} (hx : x ∈ frontier Ω) : regular z b =ᶠ[𝓝 x] kernel z := by
  have ho : x ∉ Ω := by rw [← dom.isOpen.interior_eq]; exact hx.2
  have H : (Metric.closedBall z b.rOut)ᶜ ∈ 𝓝 x :=
    Metric.isClosed_closedBall.isOpen_compl.mem_nhds (fun h => ho (hb h))
  filter_upwards [H] with y hy
  exact regular_agrees z b hy

theorem cancellation (dom : Domain Ω Γ) (c : Arcs Ω Γ) (hz : z ∈ Ω)
    (hb : Metric.closedBall z b.rOut ⊆ Ω) {u : Switched.Stream} (hu : u.Harmonic Ω)
    (hw : EqOn u.ψ (regular z b) (frontier Ω)) {U : Switched.Stream} (hU : U.Harmonic Ω)
    (ho : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 0 c.L → U.ψ x = 0) (hu0 : U.ψ z = 0) :
    (∫ t in Ioo (0:ℝ) c.L,U.ψ (c.ξ t) * wallD c (u.ψ - kernel z) t) = 0 := by
  let H := u.ψ - regular z b
  have hH : ContDiff ℝ ∞ H := u.smooth.sub (regular_smooth z b)
  have hwall : ∀ x ∈ frontier Ω, H x = 0 := fun _ hx => sub_eq_zero.mpr (hw hx)
  have h := inlet_integral dom hH hwall U.smooth ho
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hg : H =ᶠ[𝓝 (c.ξ t)] u.ψ - kernel z :=
      (EventuallyEq.refl _ _).sub (wall_germ dom hb (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self ht))))
    dsimp only [wallD]
    rw [hg.fderiv_eq]
  · have hc := residual_cancel dom hz hb hU hu0
    refine Eq.trans ?_ ((integral_neg (μ := volume.restrict Ω) (fun x => U.ψ x * residual b (x-z))).trans ?_)
    · apply setIntegral_congr_fun dom.isOpen.measurableSet
      intro x hx
      dsimp only [H]
      rw [lap_sub u.smooth.contDiffAt (regular_smooth z b).contDiffAt,
        harmonic_eq hu hx,harmonic_eq hU hx,regular_lap]
      ring
    · rw [hc,neg_zero]

/-- Existence on a smooth bounded planar domain. The normalization of the
logarithm is immaterial for cancellation against tests vanishing at the pole. -/
theorem exists_green (dom : Domain Ω Γ) {z : Plane} (hz : z ∈ Ω) : ∃ G, Green Ω z G := by
  obtain ⟨b,hb⟩ := bump_inside (dom.isOpen.mem_nhds hz)
  obtain ⟨u,hu,hw⟩ := dom.dirichlet_solver ⟨regular z b,regular_smooth z b⟩
  have hwall : EqOn u.ψ (regular z b) (frontier Ω) := hw
  refine ⟨u.ψ - kernel z,?_,?_,?_,?_,fun _ h => regularize u z h,?_⟩
  · exact fun _ hx => (u.smooth.contDiffAt.sub (kernel_smooth hx)).contDiffWithinAt
  · intro x hx hn
    rw [lap_sub u.smooth.contDiffAt (kernel_smooth hn),kernel_lap hn,harmonic_eq hu hx,sub_zero]
  · intro x hx
    exact sub_eq_zero.mpr ((hwall hx).trans (wall_germ dom hb hx).eq_of_nhds)
  · refine tendsto_atTop.mpr fun r => ?_
    have hs : Tendsto u.ψ (𝓝[≠] z) (𝓝 (u.ψ z)) :=
      (u.smooth.continuous.tendsto z).mono_left nhdsWithin_le_nhds
    filter_upwards [hs.eventually (lt_mem_nhds (show u.ψ z - 1 < u.ψ z by linarith)),
      (kernel_limit z).eventually (eventually_lt_atBot (u.ψ z - 1 - r))] with x h₁ h₂
    change r ≤ u.ψ x - kernel z x
    change u.ψ z - 1 < u.ψ x at h₁
    change kernel z x < u.ψ z - 1 - r at h₂
    linarith
  · intro Γ' c dom' U hU ho hu0
    exact cancellation dom' c hz hb hu hwall hU ho hu0

end SingleControl.Pole
