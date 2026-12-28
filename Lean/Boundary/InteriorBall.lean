module
public import Boundary.DiscSchwarz

/-!
# Nonsingularity of the inverse disc map at the wall

Use the negative of a local defining function to inscribe a tangent
disc. In the affine coordinates of that disc the boundary Schwarz
estimate applies with exterior centre twice the boundary value.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Filter Metric Spatial HalfPlane
open scoped Topology

variable {Ω Γ : Set Plane}

/-- In complex coordinates the open disc centred at b with the wall point
x on its circle lies inside the fluid. -/
theorem Domain.interiorBall (h : Domain Ω Γ) {x : Plane} (hx : x ∈ frontier Ω) :
    ∃ b : ℂ, 0 < ‖plane.symm x - b‖ ∧
      ball b ‖plane.symm x - b‖ ⊆ plane.symm '' Ω := by
  obtain ⟨ρ,hρ,hx₀,hn,hΩ⟩ := h.smooth x hx
  let S := {z : ℂ | plane z ∉ Ω ∧ z ≠ plane.symm x}
  have hd : fderiv ℝ (-(ρ ∘ plane)) (plane.symm x) ≠ 0 := by
    rw [fderiv_neg,neg_ne_zero]
    exact defining_derivative_ne_zero hρ hn
  have hw : ∀ᶠ z in 𝓝 (plane.symm x), z ∈ S → (-(ρ ∘ plane)) z ≤ 0 ∧ z ≠ plane.symm x := by
    have ht : Tendsto plane (𝓝 (plane.symm x)) (𝓝 x) :=
      by simpa using (plane.continuous.continuousAt (x := plane.symm x)).tendsto
    filter_upwards [ht.eventually hΩ] with z hz hm
    exact ⟨neg_nonpos.mpr (le_of_not_gt (fun ha => hm.1 (hz.mpr ha))),hm.2⟩
  obtain ⟨b,hb,hs⟩ := tangent_disc (hρ.comp plane.contDiff).neg (by simp [hx₀]) hd hw
  refine ⟨b,hb,?_⟩
  intro w hw'
  rw [mem_ball,dist_eq_norm] at hw'
  refine ⟨plane w,?_,plane.symm_apply_apply _⟩
  by_contra hn'
  exact hw'.not_ge (hs w ⟨hn',fun e => (lt_irrefl _ (e ▸ hw'))⟩).le

/-- A smooth map holomorphic in the fluid, with values in the unit disc,
has injective real derivative wherever its boundary value has norm one. -/
theorem Domain.interior_schwarz (h : Domain Ω Γ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : DifferentiableOn ℂ f (plane.symm '' Ω))
    (hm : MapsTo f (plane.symm '' Ω) (ball 0 1)) (x : Plane) (hx : x ∈ frontier Ω)
    (hs : ‖f (plane.symm x)‖ = 1) : Function.Injective (fderiv ℝ f (plane.symm x)) := by
  obtain ⟨b,hr,hb⟩ := h.interiorBall hx
  let a := plane.symm x - b
  let A (z : ℂ) := b + a * z
  have ha : a ≠ 0 := norm_pos_iff.mp hr
  have he : A 1 = plane.symm x := by simp [A,a]
  have hA : MapsTo A (ball 0 1) (plane.symm '' Ω) := by
    intro w hw
    rw [mem_ball,dist_zero_right] at hw
    apply hb
    rw [mem_ball,dist_eq_norm,show A w - b = a*w from add_sub_cancel_left b _,norm_mul]
    exact mul_lt_of_lt_one_right hr hw
  have h₁ : ContDiff ℝ 1 A := by unfold A; fun_prop
  have h₂ : Differentiable ℂ A := by unfold A; fun_prop
  have hval : ‖(f ∘ A) 1‖ = 1 := by rwa [Function.comp_apply,he]
  let c := (2:ℂ) * (f ∘ A) 1
  have hdist : ‖(f ∘ A) 1 - c‖ = 1 := by
    rw [show (f ∘ A) 1 - c = -((f ∘ A) 1) by unfold c; ring, norm_neg,hval]
  have hi : Function.Injective (fderiv ℝ (f ∘ A) 1) := by
    apply DiscMap.exterior_injective (b := c) (hf.comp h₁)
      (hg.comp h₂.differentiableOn hA) (norm_one (α := ℂ)) (by rw [hdist]; norm_num)
    intro w hw
    have hlt : ‖(f ∘ A) w‖ < 1 := by
      simpa [mem_ball] using hm (hA hw)
    have hc : ‖c‖ = 2 := by simp [c,he,hs]
    rw [hdist,norm_sub_rev]
    apply lt_of_lt_of_le _ (norm_sub_norm_le _ _)
    rw [hc]
    linarith
  have hder : HasDerivAt A a 1 := by
    simpa only [mul_one] using ((hasDerivAt_id' (1:ℂ)).const_mul a).const_add b
  have hcomp := ((hf.differentiable (by simp) (A 1)).hasFDerivAt.comp 1
    (hder.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [hcomp,he] at hi
  intro u v huv
  have hq : u/a = v/a := by
    apply hi
    change fderiv ℝ f (plane.symm x) (u/a*a) = fderiv ℝ f (plane.symm x) (v/a*a)
    rwa [div_mul_cancel₀ _ ha, div_mul_cancel₀ _ ha]
  exact (div_left_inj' ha).mp hq

end LocalizedBoundary
