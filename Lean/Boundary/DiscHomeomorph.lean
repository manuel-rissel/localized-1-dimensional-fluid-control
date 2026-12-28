module
public import Boundary.DiscWall

/-!
# Boundary correspondence from a nonsingular extension

Flatten the boundary by a defining function. A sufficiently small half-ball
in these coordinates has connected image in the domain. The local inverse
of the extended Riemann map sends this image into the disc, since it meets
the disc and cannot cross the circle. It therefore coincides with the
interior inverse, which gives uniqueness of the boundary preimage.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Filter Metric Spatial HalfPlane
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

/-- The domain has a basis of connected relative neighborhoods on its
interior side at each boundary point. -/
theorem Domain.interior_cap (h : Domain Ω Γ) {x : Plane} (hx : x ∈ frontier Ω)
    {U : Set Plane} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝[Ω] x, V ⊆ U ∩ Ω ∧ IsPreconnected V := by
  obtain ⟨ρ,hρ,_,hn,hsign⟩ := h.smooth x hx
  let F := fun y => (ρ y,Arc.projection (gradient ρ x) y)
  have hf : ContDiff ℝ ∞ F := hρ.prodMk (Arc.projection _).contDiff
  let A := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero (Arc.coordinate_invertible hρ hn)
  have hd : HasFDerivAt F (A : Plane →L[ℝ] Plane) x := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ F x from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hf.differentiable (by simp) _).hasFDerivAt
  have hn' : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.contDiffAt.toOpenPartialHomeomorph F hd hn'
  have hx' : x ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn'
  have ht : e x ∈ e.target := e.map_source hx'
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx'] using (e.continuousAt_symm ht).tendsto
  have hw : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ e.symm y ∈ U ∧
      (e.symm y ∈ Ω ↔ ρ (e.symm y) < 0) :=
    (e.open_target.eventually_mem ht).and ((he.eventually hU).and (he.eventually hsign))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hw
  let B := ball (e x) r ∩ {y : Plane | y.1 < 0}
  have hs : B ⊆ e.target := fun _ hy => (hr' hy.1).1
  refine ⟨e.symm '' B,?_,?_,?_⟩
  · have hb : ∀ᶠ y in 𝓝 x, e y ∈ ball (e x) r :=
      (e.continuousAt hx').tendsto.eventually (ball_mem_nhds _ hr)
    filter_upwards [self_mem_nhdsWithin,(hb.and (e.open_source.eventually_mem hx')).filter_mono
      nhdsWithin_le_nhds, hsign.filter_mono nhdsWithin_le_nhds] with y hy hy' he'
    exact ⟨e y,⟨hy'.1,he'.mp hy⟩,e.left_inv hy'.2⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨hyt,hyu,hyg⟩ := hr' hy.1
    have h₀ : ρ (e.symm y) = y.1 := congrArg Prod.fst (e.right_inv hyt)
    exact ⟨hyu,hyg.mpr (h₀.symm ▸ (show y.1 < 0 from hy.2))⟩
  · have hc : Convex ℝ B := (convex_ball _ _).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
    exact hc.isPreconnected.image _ (e.continuousOn_symm.mono hs)

namespace DiscMap

variable {d : DiscMap Ω} {f : ℂ → ℂ}

/-- The analytic extension input only concerns regularity and the
derivative on the circle. -/
def RegularExtension (d : DiscMap Ω) : Prop :=
  ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ EqOn f d.g (ball 0 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → Function.Injective (fderiv ℝ f z)

private theorem circle_limit {z : ℂ} (hz : z ∈ sphere 0 1) :
    (𝓝[ball 0 1] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,closure_ball _ one_ne_zero]
  exact sphere_subset_closedBall hz

theorem circle_frontier (h : Domain Ω Γ)
    (hf : Continuous f) (ha : EqOn f d.g (ball 0 1)) :
    MapsTo (plane ∘ f) (sphere 0 1) (frontier Ω) := by
  let ψ := Function.invFunOn d.g (ball 0 1)
  have hi := d.bij.invOn_invFunOn
  have ho : IsOpen (plane.symm '' Ω) := plane.symm.toHomeomorph.isOpen_image.mpr h.isOpen
  have hc : ContinuousOn ψ (plane.symm '' Ω) :=
    (holomorphic_inverse isOpen_ball ho d.holo d.bij (d.bij.symm hi.symm) hi).continuousOn
  have hm : MapsTo f (ball 0 1) (plane.symm '' Ω) := (d.bij.congr ha.symm).mapsTo
  intro z hz
  have := circle_limit hz
  have ht := hf.continuousWithinAt.tendsto_nhdsWithin (x := z) hm
  rw [h.isOpen.frontier_eq]
  constructor
  · apply mem_closure_of_tendsto ((plane.continuous.comp hf).continuousWithinAt
      (x := z) (s := ball 0 1)).tendsto
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨x,hx,he⟩ := hm hw
    simpa only [Function.comp_apply,← he,plane.apply_symm_apply] using hx
  · intro hmem
    have hmem' : f z ∈ plane.symm '' Ω := ⟨_,hmem,plane.symm_apply_apply _⟩
    have he : ψ ∘ f =ᶠ[𝓝[ball 0 1] z] id := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Function.comp_apply,ha hw]
      exact hi.1 hw
    have he' := tendsto_nhds_unique (((hc _ hmem').tendsto.comp ht).congr' he)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact disjoint_left.mp sphere_disjoint_ball hz
      (he' ▸ (show ψ (f z) ∈ ball 0 1 from (d.bij.symm hi.symm).mapsTo hmem'))

/-- If a branch of the local inverse exists at a circle point, the
interior determines the branch at all nearby points of the domain. -/
private theorem unique_lift (h : Domain Ω Γ) (e : OpenPartialHomeomorph ℂ Plane)
    (he : Continuous e) (hb : BijOn e (ball 0 1) Ω)
    (hfr : MapsTo e (sphere 0 1) (frontier Ω))
    {z w : ℂ} (hz : z ∈ sphere 0 1) (hw : w ∈ sphere 0 1)
    (hs : z ∈ e.source) (hwz : e w = e z) : z = w := by
  have ht := e.map_source hs
  obtain ⟨V,hV,hsub,hconn⟩ := h.interior_cap (hfr hz) (e.open_target.mem_nhds ht)
  have h₀ := circle_limit hz
  have h₁ := circle_limit hw
  have hv (x : ℂ) (hx : e x = e z) : ∀ᶠ y in 𝓝[ball 0 1] x, e y ∈ V := by
    have ht' := he.continuousWithinAt.tendsto_nhdsWithin (x := x) hb.mapsTo
    rw [hx] at ht'
    exact ht'.eventually hV
  obtain ⟨a,ha,ha',ha''⟩ := ((hv z rfl).and (eventually_mem_nhdsWithin.and
    ((e.open_source.eventually_mem hs).filter_mono nhdsWithin_le_nhds))).exists
  have hlt : ‖e.symm (e a)‖ < 1 := by
    rw [e.left_inv ha'']
    exact mem_ball_zero_iff.mp ha'
  have hcont : ContinuousOn (fun x => ‖e.symm x‖) V :=
    (e.continuousOn_symm.mono (fun _ hx => (hsub hx).1)).norm
  have hm : MapsTo e.symm V (ball 0 1) := by
    intro y hy
    rw [mem_ball_zero_iff]
    by_contra! hl
    obtain ⟨b,hb',hbe⟩ := hconn.intermediate_value ha hy hcont ⟨hlt.le,hl⟩
    have hbf := hfr (mem_sphere_zero_iff_norm.mpr hbe)
    rw [e.right_inv (hsub hb').1,h.isOpen.frontier_eq] at hbf
    exact hbf.2 (hsub hb').2
  have hev : e.symm ∘ e =ᶠ[𝓝[ball 0 1] w] id := by
    filter_upwards [hv w hwz,self_mem_nhdsWithin] with y hy hy'
    exact hb.injOn (hm hy) hy' (e.right_inv (hsub hy).1)
  have hl : Tendsto e (𝓝[ball 0 1] w) (𝓝 (e z)) := by
    rw [← hwz]
    exact he.continuousWithinAt
  have hi := tendsto_nhds_unique
    (((e.continuousAt_symm ht).tendsto.comp hl).congr' hev)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact (e.left_inv hs).symm.trans hi

/-- Boundary correspondence follows from regularity alone. -/
theorem boundary_bijective (h : Domain Ω Γ) (hf : ContDiff ℝ 1 f)
    (ha : EqOn f d.g (ball 0 1))
    (hn : ∀ z : ℂ, ‖z‖ = 1 → Function.Injective (fderiv ℝ f z)) :
    BijOn (plane ∘ f) (sphere 0 1) (frontier Ω) := by
  have hp : BijOn plane (plane.symm '' Ω) Ω := by
    refine ⟨?_,plane.injective.injOn,fun x hx => ⟨_,mem_image_of_mem plane.symm hx,?_⟩⟩
    · rintro x ⟨y,hy,rfl⟩
      rwa [plane.apply_symm_apply]
    · exact plane.apply_symm_apply _
  have hb := hp.comp (d.bij.congr ha.symm)
  have hc : ContDiff ℝ 1 (plane ∘ f) := plane.contDiff.comp hf
  have hm := circle_frontier h hf.continuous ha
  refine ⟨hm,?_,?_⟩
  · intro z hz w hw he
    have hi : Function.Injective (fderiv ℝ f z).toLinearMap :=
      hn z (mem_sphere_zero_iff_norm.mp hz)
    let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z) (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
    have hd : HasFDerivAt (plane ∘ f) (A.trans plane : ℂ →L[ℝ] Plane) z :=
      plane.hasFDerivAt.comp z (hf.differentiable (by simp) _).hasFDerivAt
    let e := hc.contDiffAt.toOpenPartialHomeomorph (plane ∘ f) hd one_ne_zero
    have hs : z ∈ e.source := hc.contDiffAt.mem_toOpenPartialHomeomorph_source hd one_ne_zero
    exact unique_lift h e hc.continuous hb hm hz hw hs he.symm
  · intro y hy
    have hcl := ((isCompact_closedBall (0:ℂ) 1).image hc.continuous).isClosed
    have hsub : closure Ω ⊆ (plane ∘ f) '' closedBall 0 1 := by
      apply closure_minimal _ hcl
      rw [← hb.image_eq]
      exact image_mono ball_subset_closedBall
    obtain ⟨z,hz,hzy⟩ := hsub hy.1
    refine ⟨z,mem_sphere_zero_iff_norm.mpr ?_,hzy⟩
    apply (mem_closedBall_zero_iff.mp hz).eq_of_not_lt
    intro hlt
    exact hy.2 (h.isOpen.interior_eq.symm ▸ (hzy ▸ hb.mapsTo (mem_ball_zero_iff.mpr hlt)))

theorem regularBoundary (h : Domain Ω Γ) (hd : d.RegularExtension) : d.RegularBoundary := by
  obtain ⟨f,hf,ha,hn⟩ := hd
  exact ⟨f,hf,ha,boundary_bijective h hf ha hn,hn⟩

end DiscMap
end LocalizedBoundary
