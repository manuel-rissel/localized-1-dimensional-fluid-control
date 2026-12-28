module
public import SingleControl.LinearFields

/-! # Restriction to the physical domain, including its boundary -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial Set

variable {U W D : Set Plane} {A : Fields} {ho : IsOpen U}

theorem same_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : Plane → E} (hu : UniqueDiffOn ℝ D)
    (hp : ∀ x ∈ D, DifferentiableAt ℝ p x)
    (hq : ∀ x ∈ D, DifferentiableAt ℝ q x) (he : EqOn p q D) :
    EqOn (fderiv ℝ p) (fderiv ℝ q) D := by
  intro x hx
  rw [← (hp x hx).fderivWithin (hu x hx),← (hq x hx).fderivWithin (hu x hx),
    fderivWithin_congr' he hx]

theorem stream_field (hu : UniqueDiffOn ℝ (U ∩ W)) {p : Plane → ℝ}
    (hd : ∀ x ∈ U ∩ W, DifferentiableAt ℝ p x)
    (h : (fun x : ↥(U ∩ W) => p x) ∈ streams A U ho W) :
    ApproximatesOn A U ho W (Extension.field p) := by
  obtain ⟨q,hq,hf,ha⟩ := h
  have he : EqOn q p (U ∩ W) := fun x hx => (hq ⟨x,hx⟩).symm
  exact ha.congr fun x hx => by simp only [Extension.field,same_derivative hu hf hd he hx]

def coordinate (c : Plane → ℂ) (x : Plane) : Plane := ((c x).re,(c x).im)
def weight (c : Plane → ℂ) (x : Plane) := ‖fderiv ℝ c x one‖ ^ 2

theorem odd_stream (c : Plane → ℂ) (hd : ∀ x ∈ U ∩ W, DifferentiableAt ℝ c x)
    (hc : ∀ x ∈ U ∩ W, fderiv ℝ c x two = Complex.I * fderiv ℝ c x one)
    (h : family (U ∩ W) c ⊆ streams A U ho W)
    {p : Plane → ℝ} (hp : Chart.OddPoly p) :
    (fun x : ↥(U ∩ W) => Chart.pull (weight c) (coordinate c) p x) ∈ streams A U ho W := by
  induction hp with
  | basic a i j =>
    have hh := Submodule.span_le.mpr h (odd_monomial _ c hd hc i j)
    convert (streams A U ho W).smul_mem a hh using 1
    funext x
    simp [Chart.pull,Chart.mon,coordinate,weight]
    ring
  | add _ _ h k =>
    convert (streams A U ho W).add_mem h k using 1
    funext x
    simp [Chart.pull,mul_add]

theorem powers_suffice (c : Plane → ℂ)
    (hd : ∀ x ∈ U ∩ W, DifferentiableAt ℝ c x)
    (hc : ∀ x ∈ U ∩ W, fderiv ℝ c x two = Complex.I * fderiv ℝ c x one)
    (hu : UniqueDiffOn ℝ (U ∩ W))
    (hw : ∀ x ∈ U ∩ W, ContDiffAt ℝ 1 (weight c) x)
    (hz : ∀ x ∈ U ∩ W, ContDiffAt ℝ 1 (coordinate c) x)
    (hi : ∀ x ∈ U ∩ W, 0 ≤ (c x).im)
    (h : family (U ∩ W) c ⊆ streams A U ho W)
    {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (h0 : ∀ t, f (t,0) = 0) :
    ApproximatesOn A U ho W (Extension.field (Chart.pull (weight c) (coordinate c) f)) := by
  intro D hD hsub ε he
  obtain ⟨p,hp,ha⟩ := Chart.velocity hD (fun x hx => hw x (hsub hx))
    (fun x hx => hz x (hsub hx)) (fun x hx => hi x (hsub hx)) hf h0 (half_pos he)
  have hs := odd_stream c hd hc h hp
  have hg := stream_field hu (fun x hx => ((hw x hx).differentiableAt (by simp)).mul
    ((hp.smooth.differentiable (by norm_num) _).comp x ((hz x hx).differentiableAt (by simp)))) hs
  obtain ⟨V,hv,hb⟩ := hg D hD hsub (ε/2) (half_pos he)
  exact ⟨V,hv,fun x hx => (dist_triangle _ _ _).trans
    ((add_le_add (ha x hx) (hb x hx)).trans_eq (add_halves ε))⟩

end SingleControl.Bracket
