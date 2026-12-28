module
public import Boundary.DiscDirichlet
public import Boundary.LayerDefs

/-!
# The Hopf lemma for a harmonic function

Write the function as the real part of a holomorphic phase A. The maximum
principle puts exp(−A) in the open unit disc. At a zero of the boundary
data the interior Schwarz estimate then forces the differential of A to
be surjective. Its real part cannot vanish.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Filter Metric Spatial HalfPlane
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

private theorem strict_disc {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hb : Bornology.IsBounded U) {F : ℂ → ℂ} (hd : DiffContOnCl ℂ F U)
    (hw : ∀ z ∈ frontier U, ‖F z‖ ≤ 1) (hp : ∃ z ∈ frontier U, ‖F z‖ < 1) :
    MapsTo F U (ball 0 1) := by
  intro z hz
  rw [mem_ball,dist_zero_right]
  by_contra! hn
  have hm : IsMaxOn (norm ∘ F) U z := fun _ hy =>
    (Complex.norm_le_of_forall_mem_frontier_norm_le hb hd hw (subset_closure hy)).trans hn
  obtain ⟨y,hy,hy'⟩ := hp
  have he : F y = F z :=
    Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm hc ho hd hz hm hy.1
  exact hn.not_gt (he ▸ hy')

private theorem phase_gradient (ho : IsOpen Ω) {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A)
    {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (he : ∀ y ∈ closure Ω, (A (plane.symm y)).re = u y)
    {x : Plane} (hx : x ∈ closure Ω)
    (hi : Function.Injective (fderiv ℝ (fun z => Complex.exp (-A z)) (plane.symm x))) :
    gradient u x ≠ 0 := by
  have ha := (hA.differentiable (by simp) (plane.symm x)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ A (plane.symm x)) := by
    change Function.Injective (fderiv ℝ (fun z => Complex.exp ((-A) z)) (plane.symm x)) at hi
    rw [ha.neg.cexp.fderiv] at hi
    intro v w hv
    apply hi
    simp only [smul_apply,neg_apply,hv]
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ A (plane.symm x)).toLinearMap)).mp hinj 1
  change fderiv ℝ A (plane.symm x) v = 1 at hv
  let f := Complex.reCLM ∘ A ∘ plane.symm
  have hf : ContDiff ℝ 1 f := Complex.reCLM.contDiff.comp (hA.comp plane.symm.contDiff)
  have hd : EqOn (fderiv ℝ f) (fderiv ℝ u) Ω := by
    intro y hy
    have h : f =ᶠ[𝓝 y] u := (ho.eventually_mem hy).mono fun z hz => he z (subset_closure hz)
    exact h.fderiv_eq
  have hp : fderiv ℝ f x = fderiv ℝ u x :=
    hd.closure (hf.continuous_fderiv (by simp)) (hu.continuous_fderiv (by simp)) hx
  have hf' := (Complex.reCLM.hasFDerivAt.comp x (ha.comp x plane.symm.hasFDerivAt)).fderiv
  have hone : fderiv ℝ u x (plane v) = 1 := by
    rw [← hp,show f = Complex.reCLM ∘ A ∘ plane.symm from rfl,hf']
    change (fderiv ℝ A (plane.symm x) (plane.symm (plane v))).re = 1
    rw [plane.symm_apply_apply,hv,Complex.one_re]
  intro hzero
  rw [← PotentialData.deriv_pair,hzero] at hone
  simp [Transit.dot] at hone

theorem Domain.harmonic_hopf (dom : Domain Ω Γ) {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hl : ∀ x ∈ Ω, planarLap u x = 0) (hw : ∀ x ∈ frontier Ω, 0 ≤ u x)
    (hp : ∃ x ∈ frontier Ω, 0 < u x) {x : Plane} (hx : x ∈ frontier Ω) (hx0 : u x = 0) :
    gradient u x ≠ 0 ∧ ∀ z ∈ Ω, 0 < u z := by
  let U := plane.symm '' Ω
  have ho : IsOpen U := plane.symm.toHomeomorph.isOpen_image.mpr dom.isOpen
  obtain ⟨d⟩ := dom.discMap
  have hc : IsPreconnected U := by
    rw [show U = _ from d.bij.image_eq.symm]
    exact (convex_ball (0:ℂ) 1).isPreconnected.image _ d.holo.continuousOn
  have hb : Bornology.IsBounded U :=
    plane.symm.toContinuousLinearMap.lipschitzWith.isBounded_image dom.bounded
  have hi := d.bij.invOn_invFunOn
  have hbij := d.bij.symm hi.symm
  have hf := holomorphic_inverse isOpen_ball ho d.holo d.bij hbij hi
  obtain ⟨A,hA,hhol,he⟩ := dom.harmonic_phase d hf hi.symm hbij (u := ⟨u,hu⟩) hl
  let F := fun z => Complex.exp (-A z)
  have hF : ContDiff ℝ 1 F := hA.neg.cexp
  have hhol' : DifferentiableOn ℂ F U := hhol.neg.cexp
  have hnorm (y : Plane) (hy : y ∈ frontier Ω) :
      ‖F (plane.symm y)‖ = Real.exp (-u y) := by
    unfold F
    rw [Complex.norm_exp,Complex.neg_re,he y hy.1]
  have hwall : frontier U = plane.symm '' frontier Ω :=
    (plane.symm.toHomeomorph.image_frontier Ω).symm
  have hm : MapsTo F U (ball 0 1) := by
    apply strict_disc ho hc hb ⟨hhol',hF.continuous.continuousOn⟩
    · rw [hwall]
      rintro _ ⟨y,hy,rfl⟩
      rw [hnorm y hy,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hw y hy)
    · obtain ⟨y,hy,hpos⟩ := hp
      rw [hwall]
      refine ⟨plane.symm y,mem_image_of_mem _ hy,?_⟩
      rw [hnorm y hy,Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr hpos
  have hs := dom.interior_schwarz hF hhol' hm x hx (by rw [hnorm x hx,hx0,neg_zero,Real.exp_zero])
  refine ⟨phase_gradient dom.isOpen hA hu he hx.1 hs,?_⟩
  intro z hz
  have ht := hm (mem_image_of_mem plane.symm hz)
  rw [mem_ball,dist_zero_right] at ht
  change ‖Complex.exp (-A (plane.symm z))‖ < 1 at ht
  rw [Complex.norm_exp,Complex.neg_re,he z (subset_closure hz),Real.exp_lt_one_iff] at ht
  exact neg_lt_zero.mp ht

end LocalizedBoundary
