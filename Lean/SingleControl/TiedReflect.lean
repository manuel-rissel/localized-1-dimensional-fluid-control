module
public import SingleControl.TiedCauchy
public import SingleControl.WallReflectionCalculus

/-! # Reflection of a signed Cauchy datum throughout the physical domain -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Reflection FlowAnalysis.PlanarHarmonic
open scoped InnerProductSpace

variable {S : Mirror} {f : Plane → ℝ} {x y : ℝ}

theorem laplace_as_div (hf : ContDiff ℝ ∞ f) (x : Plane) :
    coordinateLaplacian f x = divergence (gradient f) x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hd : fderiv ℝ (gradient f) x = gradMap.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (gradMap.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  simp [coordinateLaplacian,iteratedFDeriv_two_apply,divergence,hd,Fin.sum_univ_two,axis]

theorem mirror_laplace (S : Mirror) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    coordinateLaplacian (f ∘ S.act) x = coordinateLaplacian f (S.act x) := by
  have he : gradient (f ∘ S.act) = S.reflectTest (gradient f) := funext (S.pull_gradient hf)
  rw [laplace_as_div (hf.comp S.act_regular),laplace_as_div hf,he,S.test_divergence (smooth_gradient hf)]

theorem wallD_eq (c : Arcs Ω Γ) (f : Plane → ℝ) (x : ℝ) :
    wallD c f x = -⟪gradient f (c.ξ x),c.n x⟫_ℝ := by
  rw [← tangent_minus]
  simp [components,Jgrad,PiLp.inner_apply,Fin.sum_univ_two,add_comm]

theorem mirror_wallD (hm : MapsTo S.act Ω Ω) (hf : ContDiff ℝ ∞ f)
    (hx : x ∈ Ioo 0 c.L) (hy : y ∈ Ioo 0 c.L) (he : S.act (c.ξ x) = c.ξ y) :
    wallD c (f ∘ S.act) x = wallD c f y := by
  have hn := normal_image (c := c) hm (.inl hx) (.inl hy) he.symm
  rw [wallD_eq,wallD_eq,S.pull_gradient hf,S.self_adjoint,he,hn]

theorem mirror_sum (hm : MapsTo S.act Ω Ω) {u : Switched.Stream} (hu : u.Harmonic Ω) :
    ∀ x ∈ Ω, coordinateLaplacian (u.ψ ∘ S.act + u.ψ) x = 0 := by
  intro x hx
  have h₁ : ContDiffAt ℝ 2 (u.ψ ∘ S.act) x := (u.smooth.comp S.act_regular).contDiffAt.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 u.ψ x := u.smooth.contDiffAt.of_le (by simp)
  have he : coordinateLaplacian (u.ψ ∘ S.act + u.ψ) x =
      coordinateLaplacian (u.ψ ∘ S.act) x + coordinateLaplacian u.ψ x := by
    simp only [coordinateLaplacian,iteratedFDeriv_add_apply h₁ h₂,add_apply]
    abel
  rw [he,mirror_laplace S u.smooth,harmonic_eq hu _ (hm hx),harmonic_eq hu _ hx,zero_add]

theorem global_odd (dom : Domain Ω Γ) (hm : MapsTo S.act Ω Ω) {u : Switched.Stream}
    (hu : u.Harmonic Ω) {a b : ℝ} {τ : ℝ → ℝ}
    (hab : a < b) (hi : Ioo a b ⊆ Ioo 0 c.L) (ht : MapsTo τ (Ioo a b) (Ioo 0 c.L))
    (he : ∀ s ∈ Ioo a b, S.act (c.ξ s) = c.ξ (τ s))
    (hv : ∀ s ∈ Ioo a b, u.ψ (c.ξ (τ s)) = -u.ψ (c.ξ s))
    (hd : ∀ s ∈ Ioo a b, wallD c u.ψ (τ s) = -wallD c u.ψ s) :
    ∀ x ∈ closure Ω, u.ψ (S.act x) = -u.ψ x := by
  have hf := u.smooth.comp S.act_regular
  have hz (s) (hs : s ∈ Ioo a b) : (u.ψ ∘ S.act + u.ψ) (c.ξ s) = 0 := by
    rw [Pi.add_apply,Function.comp_apply,he s hs,hv s hs,neg_add_cancel]
  have hn (s) (hs : s ∈ Ioo a b) : wallD c (u.ψ ∘ S.act + u.ψ) s = 0 := by
    have h : wallD c (u.ψ ∘ S.act + u.ψ) s = wallD c (u.ψ ∘ S.act) s + wallD c u.ψ s := by
      rw [wallD,wallD,wallD,fderiv_add (hf.differentiable (by simp) _)
        (u.smooth.differentiable (by simp) _),add_apply]
    rw [h,mirror_wallD hm u.smooth (hi hs) (ht hs) (he s hs),hd s hs,neg_add_cancel]
  exact fun x hx => eq_neg_of_add_eq_zero_left
    (zero_of_traces dom hab hi (hf.add u.smooth) (mirror_sum hm hu) hz hn hx)

end SingleControl.Tied
