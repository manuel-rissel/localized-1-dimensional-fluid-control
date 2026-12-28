module
public import SingleControl.SeparatePatchChart
public import SingleControl.LocalTests
public import Boundary.HarmonicStream

/-! # From physical wall traces to the three local tests on one overlap component -/

@[expose] public noncomputable section
namespace SingleControl.Separate
open Set LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open FlowAnalysis.PlanarHarmonic SingleControl.Rigidity

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {a b d r s : ℝ} {R : Rigid} {g h ψ : Switched.Stream}

/-- The patch at each chosen point meets only the prescribed subarc.
Its entire interior side belongs to a single component of overlap. -/
theorem crossing_patch (dom : Domain Ω Γ) (hs : s ∈ Ioo a b)
    (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hshift : ∀ t ∈ Ioo a b, t+d ∈ Ioo 0 c.L)
    (hR : ∀ t ∈ Ioo a b, R.act (c.ξ t) = c.ξ (t+d) ∧
      R.linear ((inlet c).normal t) = (inlet c).normal (t+d)) :
    ∃ x ∈ Ω ∩ R.act ⁻¹' Ω, ∃ D, c.ξ s ∈ D ∧ Patch Ω (overlap Ω R x) D ∧
      frontier Ω ∩ D ⊆ c.ξ '' Ioo a b := by
  obtain ⟨D,hD,ho,hc,⟨x,hx⟩,hiD,he,hw,hr⟩ := crossing_domain dom hs hi hshift hR
  have hsub : Ω ∩ D ⊆ Ω ∩ R.act ⁻¹' Ω := fun z hz => ⟨hz.1,(hr z hz.2).mp hz.1⟩
  have hin : Ω ∩ D ⊆ overlap Ω R x := hiD.subset_connectedComponentIn hx hsub
  exact ⟨x,hsub hx,D,hD,⟨ho,hc,⟨x,hin hx,hx.2⟩,he,hin⟩,hw⟩

theorem wallData_of_traces {D : Set Plane} {x : Plane}
    (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hR : ∀ s ∈ Ioo a b, R.act (c.ξ s) = c.ξ (s+d) ∧
      R.linear ((inlet c).normal s) = (inlet c).normal (s+d))
    (hD : frontier Ω ∩ D ⊆ c.ξ '' Ioo a b)
    {u : Switched.Stream} (hu : u.Harmonic Ω)
    (hv : ∀ s ∈ Ioo a b, u.ψ (c.ξ (s+d)) = u.ψ (c.ξ s) + r)
    (hn : ∀ s ∈ Ioo a b, fderiv ℝ u.ψ (c.ξ (s+d)) ((inlet c).normal (s+d)) =
      fderiv ℝ u.ψ (c.ξ s) ((inlet c).normal s)) :
    WallData Ω (overlap Ω R x) D (u.ψ ∘ R.act - fun z => u.ψ z + r) := by
  have hzero : ∀ y ∈ Ω, coordinateLaplacian u.ψ y = 0 := by
    intro y hy
    simp only [coordinateLaplacian,iteratedFDeriv_two_apply]
    exact hu _ hy
  refine ⟨(u.smooth.comp R.smooth).sub (u.smooth.add contDiff_const),?_,?_,?_⟩
  · intro y hy
    exact rigid_difference_laplacian R u.smooth hzero r
      (connectedComponentIn_subset _ x hy)
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := hD hy
    exact (cauchy_of_traces hi hR u.smooth hv hn hs).1
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := hD hy
    exact (cauchy_of_traces hi hR u.smooth hv hn hs).2

/-- The two positive solutions have equal values and outward derivatives
on corresponding arcs. For the stream only the derivative of its wall
trace is prescribed, so a single additive constant is retained. -/
theorem localTests_of_traces (dom : Domain Ω Γ) (hab : a < b)
    (hi : Ioo a b ⊆ Ioo 0 c.L)
    (hs : ∀ s ∈ Ioo a b, s+d ∈ Ioo 0 c.L)
    (hR : ∀ s ∈ Ioo a b, R.act (c.ξ s) = c.ξ (s+d) ∧
      R.linear ((inlet c).normal s) = (inlet c).normal (s+d))
    (ht : ∀ s ∈ Ioo a b, p.u (s+d) = p.u s)
    (hg : g.Harmonic Ω) (hh : h.Harmonic Ω) (hp : ψ.Harmonic Ω)
    (hpg : ∀ z ∈ Ω, 0 < g.ψ z) (hph : ∀ z ∈ Ω, 0 < h.ψ z)
    (hd : ∀ z ∈ frontier Ω, g.ψ z * h.ψ z = 0)
    (hdψ : ∀ s ∈ Ioo 0 c.L, deriv (ψ.ψ ∘ c.ξ) s = -p.u s)
    (eg : ∀ s ∈ Ioo a b, g.ψ (c.ξ (s+d)) = g.ψ (c.ξ s))
    (eh : ∀ s ∈ Ioo a b, h.ψ (c.ξ (s+d)) = h.ψ (c.ξ s))
    (ng : ∀ s ∈ Ioo a b, fderiv ℝ g.ψ (c.ξ (s+d)) ((inlet c).normal (s+d)) =
      fderiv ℝ g.ψ (c.ξ s) ((inlet c).normal s))
    (nh : ∀ s ∈ Ioo a b, fderiv ℝ h.ψ (c.ξ (s+d)) ((inlet c).normal (s+d)) =
      fderiv ℝ h.ψ (c.ξ s) ((inlet c).normal s))
    (np : ∀ s ∈ Ioo a b, fderiv ℝ ψ.ψ (c.ξ (s+d)) ((inlet c).normal (s+d)) =
      fderiv ℝ ψ.ψ (c.ξ s) ((inlet c).normal s)) :
    LocalTests p R := by
  obtain ⟨s,h₀⟩ := nonempty_Ioo.mpr hab
  obtain ⟨x,hx,D,_,hD,hw⟩ := crossing_patch dom h₀ hi hs hR
  obtain ⟨r,hr⟩ := constant_jump hi hs ht ψ.smooth hdψ
  refine ⟨x,hx,D,hD,g.ψ,h.ψ,ψ.ψ,g.smooth.continuous,h.smooth.continuous,
    ψ.smooth.continuous,hpg,hph,hd,hdψ,?_,?_,r,wallData_of_traces hi hR hw hp hr np⟩
  · simpa only [add_zero] using wallData_of_traces (x := x) (r := 0) hi hR hw hg
      (fun t h => (eg t h).trans (add_zero _).symm) ng
  · simpa only [add_zero] using wallData_of_traces (x := x) (r := 0) hi hR hw hh
      (fun t h => (eh t h).trans (add_zero _).symm) nh

end SingleControl.Separate
