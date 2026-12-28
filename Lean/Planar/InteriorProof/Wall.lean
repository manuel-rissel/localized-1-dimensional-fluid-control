module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallCurve
public import Planar.InteriorProof.WallBasis

/-!
# Rigid normal components on a smooth bounded domain

This supplies the independent normal coordinates used in the constrained trace argument.
When the angular velocity is used as a tangent, its length converts
arclength integration to integration in the angular variable.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial

variable {Ω Γ : Set Plane}

theorem wallGeometry_disc (dom : Domain Ω Γ) :
    ∃ G : WallGeometry Ω, AngularParametrized Ω G.γ := by
  obtain ⟨γ,hγ,hi,he,hw,hc,hdisc⟩ := angular_curve dom
  obtain ⟨n,b,coeff,hm,hs,hv⟩ := rigid_weights hγ he
  refine ⟨⟨γ,hγ,hi,he,hw,hc,n,b,coeff,hm,hs,hv,?_⟩,hdisc⟩
  intro x hx
  obtain ⟨t,rfl⟩ := hc x hx
  obtain ⟨ρ,a,hρ,hn,hz,ha⟩ := wall_normal_scaling dom hγ hw t.val (hi _)
  refine ⟨ρ,a • b t,hρ,hn,hz,?_⟩
  intro p
  rw [map_smul,smul_eq_mul,hv,ha]

theorem wallGeometry (dom : Domain Ω Γ) : Nonempty (WallGeometry Ω) := by
  obtain ⟨G,_⟩ := wallGeometry_disc dom
  exact ⟨G⟩

end Planar.Interior
