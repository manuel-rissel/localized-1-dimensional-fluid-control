module

public import Planar.InteriorProof.WallRectangle

/-!
# The full-wall divergence theorem in angular coordinates

In inverse polar coordinates the two radial edges cancel and the edge
at radius zero is constant. Only the outer wall contributes. The same
angular parametrization supplies the moments and the outward flux.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open LocalizedBoundary.HalfPlane Angular
open scoped ContDiff Real

variable {Ω Γ : Set Plane}

theorem AngularParametrized.flux {γ : ℝ → Plane} (h : AngularParametrized Ω γ) :
    WallFlux Ω γ := by
  obtain ⟨F,hF,hh,hb,hγ⟩ := h
  have he : γ = fun t => Angular.chart F (1,t) := by
    rw [hγ]
    funext t
    have h₀ : plane.symm (polarCoord.symm (1,t)) = Complex.exp (t * Complex.I) := by
      apply plane.injective
      rw [plane.apply_symm_apply,polarCoord_symm_apply]
      ext <;> simp [plane,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    change _ = plane (F (plane.symm (polarCoord.symm (1,t))))
    rw [h₀]
  have hz (t : ℝ) : Angular.chart F (0,t) = Angular.chart F (0,0) := by
    simp [Angular.chart]
  have hp (r : ℝ) : Angular.chart F (r,π) = Angular.chart F (r,-π) := by
    simp [Angular.chart]
  intro X hx
  rw [he,integral_chart hF hh hb]
  exact polar_flux (chart_regular hF) (fun _ hq => chart_smooth hh hq) hx hz hp

theorem wallGeometry_flux (dom : Domain Ω Γ) :
    ∃ G : WallGeometry Ω, WallFlux Ω G.γ := by
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  exact ⟨G,hG.flux⟩

end Planar.Interior
