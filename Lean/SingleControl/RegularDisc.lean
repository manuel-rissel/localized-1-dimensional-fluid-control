module
public import SingleControl.SmoothDisc

/-! # A smooth disc coordinate on the whole closed region -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Set Metric Filter
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

structure Disc (Ω : Set Plane) where
  F : ℂ → ℂ
  smooth : ContDiff ℝ ∞ F
  analytic : DifferentiableOn ℂ F (plane.symm '' Ω)
  inside : MapsTo F (plane.symm '' Ω) (ball 0 1)
  wall : ∀ x ∈ frontier Ω, ‖F (plane.symm x)‖ = 1
  injective : InjOn (F ∘ plane.symm) (closure Ω)
  regular : ∀ x ∈ closure Ω, Function.Injective (fderiv ℝ F (plane.symm x))

theorem disc (h : Domain Ω Γ) : Nonempty (Disc Ω) := by
  obtain ⟨d⟩ := h.discMap
  obtain ⟨F,hs,ha,hi,hm,hw⟩ := smooth_inverse d h h.dirichlet_solver
  obtain ⟨g,hg,he⟩ := h.disc_extension d
  let G := plane ∘ g
  let f := F ∘ plane.symm
  have heq : EqOn (G ∘ f) id Ω := by
    intro x hx
    have hx' := mem_image_of_mem plane.symm hx
    simp only [G,f,Function.comp_apply,he (hm hx'),hi.1 hx',plane.apply_symm_apply,id_eq]
  have hi' : LeftInvOn G f (closure Ω) :=
    heq.closure (plane.continuous.comp (hg.continuous.comp
      (hs.continuous.comp plane.symm.continuous))) continuous_id
  refine ⟨⟨F,hs,ha,hm,hw,hi'.injOn,?_⟩⟩
  intro x hx
  by_cases hx' : x ∈ Ω
  · have hu : IsOpen (plane.symm '' Ω) := plane.symm.toHomeomorph.isOpen_image.mpr h.isOpen
    have hz := mem_image_of_mem plane.symm hx'
    have hgf : g ∘ F =ᶠ[𝓝 (plane.symm x)] id :=
      (hu.eventually_mem hz).mono fun y hy => (he (hm hy)).trans (hi.1 hy)
    have hf := (hs.differentiable (by simp) (plane.symm x)).hasFDerivAt
    have hd := ((hg.differentiable (by simp) _).hasFDerivAt.comp _ hf).fderiv
    rw [hgf.fderiv_eq,fderiv_id] at hd
    exact Function.LeftInverse.injective
      (f := fderiv ℝ F (plane.symm x)) (g := fderiv ℝ g (F (plane.symm x)))
      fun v => DFunLike.congr_fun hd.symm v
  · have hb : x ∈ frontier Ω := ⟨hx,fun h => hx' (interior_subset h)⟩
    exact h.interior_schwarz (hs.of_le (by simp)) ha hm x hb (hw x hb)

end SingleControl.Chart
