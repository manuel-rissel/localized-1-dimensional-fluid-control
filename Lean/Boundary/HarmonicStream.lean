module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.FirstStream

/-!
# Harmonic replacement of a switched stream

Only the tangential derivative of the stream enters the normal velocity.
Two ambient smooth extensions of the same Dirichlet data therefore give
the same normal velocity on the entire wall. For this transfer we need
only a local defining function, including at points outside the chart.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial
open scoped ContDiff Topology

variable {Ω Γ : Set Plane}

/-- The Euclidean Laplace equation in the fluid. -/
def Switched.Stream.Harmonic (s : Switched.Stream) (Ω : Set Plane) : Prop :=
  ∀ z ∈ Ω, fderiv ℝ (fderiv ℝ s.ψ) z (1,0) (1,0) +
    fderiv ℝ (fderiv ℝ s.ψ) z (0,1) (0,1) = 0

/-- Classical smooth Dirichlet solvability, with the data and the
solution represented by their smooth ambient extensions. -/
def SmoothDirichlet (Ω : Set Plane) : Prop :=
  ∀ s : Switched.Stream, ∃ u : Switched.Stream, u.Harmonic Ω ∧ EqOn u.ψ s.ψ (frontier Ω)

omit spatialPair in
/-- Two streams with the same trace have the same normal velocity.
The defining function gives the normal without a normalizing factor. -/
theorem Switched.Stream.normal_eq_near {u s : Switched.Stream}
    {z : Plane} (hz : z ∈ frontier Ω)
    (he : ∀ᶠ x in 𝓝 z, x ∈ frontier Ω → u.ψ x = s.ψ x)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hn : gradient ρ z ≠ 0)
    (hsign : ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) :
    fderiv ℝ ρ z (Extension.field u.ψ z) = fderiv ℝ ρ z (Extension.field s.ψ z) := by
  let v := gradient ρ z
  let p := Arc.projection v
  let F : Plane → Plane := fun x => (ρ x,p x)
  have hs : ContDiff ℝ ∞ F := hρ.prodMk p.contDiff
  obtain ⟨g,hg,hgi⟩ := Arc.inverse_near hs (Arc.coordinate_invertible hρ hn)
  let P : ℝ → Plane := fun t => (0,t)
  let γ := g ∘ P
  let t := p z
  have hP : ContDiff ℝ ∞ P := contDiff_const.prodMk contDiff_id
  have hp : P t = F z := Prod.ext (Chart.defining_zero hρ.continuous hz hsign).symm rfl
  rw [← hp] at hg hgi
  have hγ : γ t = z := hg
  have hγ' : ContDiffAt ℝ ∞ γ t := hgi.self_of_nhds.2.comp t hP.contDiffAt
  have hlim : Tendsto γ (𝓝 t) (𝓝 z) := by
    simpa only [hγ] using hγ'.continuousAt.tendsto
  have hi : F ∘ γ =ᶠ[𝓝 t] P := by
    filter_upwards [hP.continuous.continuousAt.eventually hgi] with r hr using hr.1
  have hw : u.ψ ∘ γ =ᶠ[𝓝 t] s.ψ ∘ γ := by
    filter_upwards [hP.continuous.continuousAt.eventually hgi,
      hP.continuous.continuousAt.eventually hgi.eventually_nhds,
      hlim.eventually hsign.eventually_nhds,hlim.eventually he] with r hr hb hr' he'
    exact he' (Arc.zero_frontier (ρ := ρ) hr.2.continuousAt
      (hb.mono fun x hx => congrArg Prod.fst hx.1) hr')
  have hd := (hγ'.differentiableAt (by simp)).hasDerivAt
  have h₁ : HasDerivAt (ρ ∘ γ) 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (hi.mono fun r hr => congrArg Prod.fst hr)
  have h₂ : HasDerivAt (p ∘ γ) 1 t := (hasDerivAt_id' t).congr_of_eventuallyEq
    (hi.mono fun r hr => congrArg Prod.snd hr)
  have h₃ := ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).unique h₁
  rw [hγ] at h₃
  have ht := Arc.tangent h₃ ((p.hasFDerivAt.comp_hasDerivAt t hd).unique h₂)
    (Arc.detFactor_pos hn)
  have h₀ := congrArg (fun w : Vec => w 0) ht
  have h₁' := congrArg (fun w : Vec => w 1) ht
  simp [vector] at h₀ h₁'
  have hh := ((u.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).unique
    (((s.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq hw)
  rw [hγ,FlowAnalysis.PhysicalStress.clm_apply_coordinates,
    FlowAnalysis.PhysicalStress.clm_apply_coordinates (fderiv ℝ s.ψ z),h₀,h₁'] at hh
  simp only [smul_eq_mul,v] at hh
  rw [← PotentialData.deriv_pair,← PotentialData.deriv_pair]
  simp [Transit.dot,Extension.field]
  apply mul_left_cancel₀ (inv_ne_zero (Arc.detFactor_pos hn).ne')
  linear_combination -hh

omit spatialPair in
theorem Switched.Stream.normal_eq {u s : Switched.Stream}
    (he : EqOn u.ψ s.ψ (frontier Ω)) {z : Plane} (hz : z ∈ frontier Ω)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hn : gradient ρ z ≠ 0)
    (hsign : ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) :
    fderiv ℝ ρ z (Extension.field u.ψ z) = fderiv ℝ ρ z (Extension.field s.ψ z) :=
  normal_eq_near hz (Eventually.of_forall fun _ hx => he hx) hρ hn hsign

namespace Spatial.Chart
variable (c : Chart Ω Γ)

omit spatialPair in
/-- The harmonic solution has the prescribed normal trace everywhere.
On the complement of the chart it is tangent to the wall. -/
theorem harmonic_profile_stream {P : ℝ → ℝ × ℝ}
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hD : SmoothDirichlet Ω)
    (hp : ContDiff ℝ ∞ P) (hs : tsupport P ⊆ Icc (1:ℝ) 4)
    (hflux : (∫ y, (P y).1) = 0) :
    ∃ u : Switched.Stream, u.Harmonic Ω ∧ (∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1)
      (Extension.field u.ψ (c.ξ y)) = (P y).1 / c.rate y) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) 5 →
        ∀ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ → gradient ρ x ≠ 0 →
          (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) → fderiv ℝ ρ x (Extension.field u.ψ x) = 0 := by
  obtain ⟨s,h,hoff⟩ := c.profile_stream ht hp hs hflux
  obtain ⟨u,hu,he⟩ := hD s
  refine ⟨u,hu,?_,?_⟩
  · intro y hy
    obtain ⟨ρ,hρ,_,hn,hsign,hN⟩ := c.normal y hy
    have hv := Switched.Stream.normal_eq he (c.wall (c.image hy)) hρ hn hsign
    rw [← h y hy, PotentialData.deriv_normal hN, PotentialData.deriv_normal hN, hv]
  intro x hx h ρ hρ hn hsign
  rw [Switched.Stream.normal_eq he hx hρ hn hsign,hoff x hx h,map_zero]

/-- Harmonic first pulse with the required inlet value, also at y = 2. -/
theorem harmonic_first_stream
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    (hD : SmoothDirichlet Ω) :
    ∃ first : Switched.Stream, first.Harmonic Ω ∧ ∀ y ∈ Ioc (1:ℝ) 2,
      Transit.dot (c.n y 0,c.n y 1) (Extension.field first.ψ (c.ξ y)) = -inlet c y := by
  obtain ⟨s,hs,h,_⟩ := c.harmonic_profile_stream ht hD
    GatePair.P₁_smooth GatePair.P₁_localized GatePair.P₁_flux
  refine ⟨s, hs, fun y hy => ?_⟩
  have hy0 : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hg := GatePair.g_off y (by intro h; linarith [h.1,hy.2])
  rw [h _ hy0]
  simp [GatePair.P₁,hg,inlet,c.rate_inlet y ⟨hy.1.le,hy.2⟩,neg_div]

end Spatial.Chart
end LocalizedBoundary
