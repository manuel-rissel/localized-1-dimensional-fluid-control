module

public import Boundary.DiscSchwarz
public import Boundary.LocalRegularity

/-!
# Passing from the inverse Riemann map to the parametrization

Compactness supplies a preimage on the wall for each point on the circle.
The local inverse there sends a small disc cap into the domain. Indeed
the cap is connected, its image meets the domain, and no image point can
lie on the wall. Thus the inverse agrees with the prescribed holomorphic
parametrization throughout the cap. A real partition of unity patches
these local extensions.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.DiscMap
open Set Filter Metric Spatial HalfPlane
open scoped Topology Manifold

variable {Ω Γ : Set Plane}

/-- Each circle point has at least one preimage on the wall. -/
theorem lift_circle (h : Domain Ω Γ) {F : Plane → ℂ} (hf : Continuous F)
    (hi : BijOn F Ω (ball 0 1)) {z : ℂ} (hz : z ∈ sphere 0 1) :
    ∃ x ∈ frontier Ω, F x = z := by
  have hs : closure (ball (0:ℂ) 1) ⊆ F '' closure Ω := by
    apply closure_minimal _ (h.bounded.isCompact_closure.image hf).isClosed
    rw [← hi.image_eq]
    exact image_mono subset_closure
  rw [closure_ball _ one_ne_zero] at hs
  obtain ⟨x,hx,he⟩ := hs (sphere_subset_closedBall hz)
  refine ⟨x,⟨hx,?_⟩,he⟩
  intro hm
  exact disjoint_left.mp sphere_disjoint_ball hz (he ▸ hi.mapsTo (interior_subset hm))

/-- The local inverse cannot cross the wall over the open disc. -/
theorem inverse_cap (h : Domain Ω Γ) (e : OpenPartialHomeomorph Plane ℂ)
    (hm : MapsTo e Ω (ball 0 1)) (hb : MapsTo e (frontier Ω) (sphere 0 1))
    {x : Plane} (hx : x ∈ frontier Ω) (hs : x ∈ e.source) :
    ∀ᶠ z in 𝓝 (e x), z ∈ ball 0 1 → e.symm z ∈ Ω := by
  have ht := e.map_source hs
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds ht)
  let B := ball (e x) r ∩ ball (0:ℂ) 1
  have hsub : B ⊆ e.target := fun _ hz => hr' hz.1
  have hconn : IsPreconnected (e.symm '' B) :=
    ((convex_ball (e x) r).inter (convex_ball (0:ℂ) 1)).isPreconnected.image _
      (e.continuousOn_symm.mono hsub)
  have hmeet : (e.symm '' B ∩ Ω).Nonempty := by
    have hv : ∀ᶠ y in 𝓝 x, e y ∈ ball (e x) r :=
      (e.continuousAt hs).tendsto.eventually (ball_mem_nhds _ hr)
    obtain ⟨y,hy,hy',hys⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually
      (hv.and (e.open_source.eventually_mem hs))).exists
    exact ⟨y,⟨e y,⟨hy',hm hy⟩,e.left_inv hys⟩,hy⟩
  have hall : e.symm '' B ⊆ Ω := by
    apply hconn.subset_of_closure_inter_subset h.isOpen hmeet
    rintro y ⟨hy,z,hz,rfl⟩
    by_contra ho
    have hw := hb (show e.symm z ∈ frontier Ω from ⟨hy,fun hy' => ho (interior_subset hy')⟩)
    rw [e.right_inv (hsub hz)] at hw
    exact disjoint_left.mp sphere_disjoint_ball hw hz.2
  filter_upwards [ball_mem_nhds (e x) hr] with z hz
  intro hz'
  exact hall (mem_image_of_mem e.symm ⟨hz,hz'⟩)

/-- A local extension at every circle point suffices. -/
theorem patch_circle (d : DiscMap Ω)
    (hw : ∀ z ∈ sphere (0:ℂ) 1, ∃ g : ℂ → ℂ,
      ContDiffAt ℝ 1 g z ∧ ∀ᶠ y in 𝓝 z, y ∈ ball 0 1 → g y = d.g y) :
    d.C1Extension := by
  let t : ℂ → Set ℂ := fun z ↦ {w | z ∈ ball 0 1 → w = d.g z}
  have ht (z) : Convex ℝ (t z) := (convex_singleton (d.g z)).setOfPred_const_imp
  have hd : ContDiffOn ℝ 1 d.g (ball 0 1) :=
    (d.holo.contDiffOn isOpen_ball).restrict_scalars ℝ
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := 1) ht (by
    intro z
    by_cases hz : z ∈ ball (0:ℂ) 1
    · exact ⟨_,isOpen_ball.mem_nhds hz,d.g,hd.contMDiffOn,fun _ _ _ => rfl⟩
    by_cases hc : z ∈ closure (ball (0:ℂ) 1)
    · have hs : z ∈ sphere (0:ℂ) 1 := by
        rw [← frontier_ball _ one_ne_zero]
        exact ⟨hc,fun h => hz (interior_subset h)⟩
      obtain ⟨u,hu,he⟩ := hw z hs
      refine ⟨_,(hu.eventually (by simp)).and he,u,?_,fun _ hy => hy.2⟩
      exact ContDiffOn.contMDiffOn fun _ hy => hy.1.contDiffWithinAt
    · exact ⟨_,isClosed_closure.isOpen_compl.mem_nhds hc,fun _ ↦ 0,
        contMDiffOn_const,fun _ hy h ↦ (hy (subset_closure h)).elim⟩)
  exact ⟨g,g.contMDiff.contDiff,fun z hz ↦ hg z hz⟩

/-- A nonsingular extension of the inverse on the closed fluid domain
gives the required extension of the disc parametrization. -/
theorem of_inverse_extension (d : DiscMap Ω) (h : Domain Ω Γ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hi : InvOn d.g f (plane.symm '' Ω) (ball 0 1))
    (hb : ∀ x ∈ frontier Ω, ‖f (plane.symm x)‖ = 1)
    (hd : ∀ x ∈ frontier Ω, Function.Injective (fderiv ℝ f (plane.symm x))) :
    d.C1Extension := by
  let F := f ∘ plane.symm
  have hF : ContDiff ℝ 1 F := hf.comp plane.symm.contDiff
  have hbij : BijOn F Ω (ball 0 1) :=
    (d.bij.symm hi).comp (plane.symm.injective.injOn.bijOn_image)
  have hfr : MapsTo F (frontier Ω) (sphere 0 1) :=
    fun x hx => mem_sphere_zero_iff_norm.mpr (hb x hx)
  apply d.patch_circle
  intro z hz
  obtain ⟨x,hx,rfl⟩ := lift_circle h hF.continuous hbij hz
  have hin : Function.Injective (fderiv ℝ f (plane.symm x)).toLinearMap := hd x hx
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (plane.symm x))
    (LinearMap.ker_eq_bot.mpr hin) (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp hin))
  have hD : HasFDerivAt F (plane.symm.trans A : Plane →L[ℝ] ℂ) x :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp x plane.symm.hasFDerivAt
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hD one_ne_zero
  have hs : x ∈ e.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have ht : e x ∈ e.target := e.map_source hs
  have hc : ContDiffAt ℝ 1 e.symm (e x) := by
    apply e.contDiffAt_symm (f₀' := plane.symm.trans A) ht
    · rw [e.left_inv hs]
      exact hD
    · exact hF.contDiffAt
  refine ⟨plane.symm ∘ e.symm,plane.symm.contDiff.contDiffAt.comp _ hc,?_⟩
  change ∀ᶠ w in 𝓝 (e x), w ∈ ball 0 1 → plane.symm (e.symm w) = d.g w
  filter_upwards [inverse_cap h e hbij.mapsTo hfr hx hs,e.open_target.eventually_mem ht]
    with w hw hwt
  intro hw'
  have hinv := hi.1 (mem_image_of_mem plane.symm (hw hw'))
  change d.g (e (e.symm w)) = plane.symm (e.symm w) at hinv
  rw [e.right_inv hwt] at hinv
  exact hinv.symm

end LocalizedBoundary.DiscMap
