module
public import Boundary.SeeleyExtension
public import Boundary.SmoothReplacement
public import Boundary.PullbackConstruction

/-!
# The Dirichlet problem and the two fixed harmonic fields

The smooth solution is an ambient representative. The two harmonic
fields and their traces are chosen before the time, viscosity, body
force, initial velocity, target and observation map.
-/
@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial
open scoped ContDiff

variable {Ω Γ : Set Plane}

omit spatialPair in
theorem Domain.smooth_poisson_solution (h : Domain Ω Γ)
    (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
      ∀ z ∈ Ω, fderiv ℝ (fderiv ℝ u) z (1,0) (1,0) +
        fderiv ℝ (fderiv ℝ u) z (0,1) (0,1) = f z :=
  h.smooth_poisson h.local_smooth_extension f hf

omit spatialPair in
theorem Domain.dirichlet_solver (h : Domain Ω Γ) : SmoothDirichlet Ω :=
  h.smooth_dirichlet h.local_smooth_extension

omit spatialPair in
theorem Domain.disc_extension (h : Domain Ω Γ) (d : DiscMap Ω) : d.C1Extension :=
  d.c1_of_dirichlet h h.dirichlet_solver

theorem Domain.fixed_lifts (h : Domain Ω Γ) :
    ∃ c : Chart Ω Γ, c.Uniform ∧ (∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.L • turn (c.n y)) ∧
      c.WallPair ∧ c.Embedded ∧ ∃ lifts : HarmonicLifts c, ∀ S : ℝ, lifts.Pullbacks S := by
  obtain ⟨c,hu,hor,hp,hc⟩ := h.embedded_profiles
  obtain ⟨lifts⟩ := h.harmonic_lifts h.dirichlet_solver
    (fun y hy => by rw [hu y]; exact hor y hy) hc
  exact ⟨c,hu,hor,hp,hc,lifts,lifts.pullbacks⟩

end LocalizedBoundary
