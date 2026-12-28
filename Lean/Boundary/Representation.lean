module
public import Boundary.AngleTrace
public import Boundary.DirichletTrace
public import Boundary.HalfPlaneUnique
public import Boundary.RealAxis
public import Boundary.DiscSchwarz

/-!
# Identifying the harmonic lift with the explicit integral

Subtract the smooth Dirichlet solution from the angular integral in the
upper half-plane. Both terms are bounded and harmonic. The difference
has zero trace at every finite real point. The mean value property
after a change of disc coordinate gives uniqueness, even though we
have prescribed no limit at infinity.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.WallExtension
open Set Spatial HalfPlane MeasureTheory Filter InnerProductSpace
open scoped Topology
variable {Ω Γ : Set Plane} {d : DiscMap Ω} {c : Chart Ω Γ} (a : WallExtension d c)

omit spatialPair in
theorem pulled_harmonic (ho : IsOpen Ω) {u : Switched.Stream} (hu : u.Harmonic Ω) :
    HarmonicOnNhd (u.ψ ∘ a.F ∘ plane) {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hh := d.holo.comp (cayley_holo a.phase) (cayley_bij a.unitPhase).mapsTo
  intro z hz
  have he (w : ℂ) (hw : 0 < w.im) : a.F (plane w) = plane ((d.g ∘ cayley a.phase) w) := by
    rw [a.extend (show plane w ∈ upper from hw),DiscMap.chart,realChart,plane.symm_apply_apply]
  have hm : (d.g ∘ cayley a.phase) z ∈ plane ⁻¹' Ω := by
    rw [mem_preimage,← he z hz]
    exact a.bij.mapsTo hz
  apply (harmonicAt_congr_nhds _).mp
    (harmonic_comp (hu.on_plane ho _ hm) (hh.analyticOnNhd hU _ hz))
  filter_upwards [hU.eventually_mem hz] with w hw
  simp only [Function.comp_apply,he w hw]

theorem representation (dom : Domain Ω Γ) (hd : d.RegularBoundary)
    (hD : SmoothDirichlet Ω) :
    ∃ u : Switched.Stream, u.Harmonic Ω ∧ EqOn u.ψ a.stream Ω := by
  obtain ⟨u,hu,ht,hz⟩ := c.dirichlet_trace hD
  obtain ⟨hw,hi⟩ := a.realAxis hd
  let f : ℂ → ℝ := (angleStream a.s ∘ plane) - (u.ψ ∘ a.F ∘ plane)
  have hh : HarmonicOnNhd f {z : ℂ | 0 < z.im} := fun z h =>
    (wallStream_harmonic flux_continuous flux_compact a.labels z h).sub
      (a.pulled_harmonic dom.isOpen hu z h)
  have hb : ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ C := by
    obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
      u.smooth.continuous.continuousOn
    exact ⟨(∫ y, |flux y|) / 2 + C, fun z h =>
      (norm_sub_le _ _).trans (add_le_add (wallStream_bound (s := a.s) flux_integrable (plane z))
        (hC _ (subset_closure (a.bij.mapsTo (show plane z ∈ upper from h)))))⟩
  have hl (t : ℝ) : Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (t:ℂ)) (𝓝 0) := by
    have hp : Tendsto plane (𝓝[{z : ℂ | 0 < z.im}] (t:ℂ)) (𝓝[upper] (t,0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa [plane] using (plane.continuous.continuousWithinAt
        (x := (t:ℂ)) (s := {z : ℂ | 0 < z.im})).tendsto,self_mem_nhdsWithin⟩
    have h₁ := (a.real_trace hw hi ht hz t).comp hp
    have h₂ : Tendsto (u.ψ ∘ a.F) (𝓝[upper] (t,0)) (𝓝 (u.ψ (a.F (t,0)))) :=
      (u.smooth.continuous.comp a.regular.continuous).continuousAt.continuousWithinAt
    simpa only [f,Pi.sub_def,Function.comp_def,sub_self] using h₁.sub (h₂.comp hp)
  refine ⟨u,hu,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := a.bij.surjOn hx
  have hm : 0 < (plane.symm p).im := by simpa [plane] using (show 0 < p.2 from hp)
  have he := sub_eq_zero.mp (upper_unique hh hb hl _ hm)
  rw [stream,Function.comp_apply,a.leftInverse hp]
  simpa only [Function.comp_apply,plane.apply_symm_apply] using he.symm

end LocalizedBoundary.WallExtension
