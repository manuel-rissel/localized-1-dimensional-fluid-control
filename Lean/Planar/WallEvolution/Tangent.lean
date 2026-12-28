module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.Operator
public import Planar.InteriorProof.WallCurve

/-! # The wall condition follows from the reconstructed stream -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage

variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s S t a ε δ : ℝ} {v z : X Ω}

open WallDepth (wallNormal)
open FlowAnalysis.PhysicalStress (clm_apply_coordinates)

private theorem det_zero {u : Plane} (hu : u ≠ 0) {a b c d : ℝ}
    (ha : u.1*a + u.2*b = 0) (hc : u.1*c + u.2*d = 0) : -b*c+a*d = 0 := by
  by_cases h : u.1 = 0
  · have h' : u.2 ≠ 0 := fun he => hu (Prod.ext h he)
    apply (mul_eq_zero.mp (show u.2 * (-b*c+a*d) = 0 from ?_)).resolve_left h'
    linear_combination a * hc - c * ha
  apply (mul_eq_zero.mp (show u.1 * (-b*c+a*d) = 0 from ?_)).resolve_left h
  linear_combination d * ha - b * hc

theorem stream_tangent (dom : Domain Ω Γ) {p : Plane → ℝ} (hp : ContDiff ℝ ∞ p)
    (hz : ∀ x ∈ frontier Ω, p x = 0) (x : Plane) (hx : x ∈ frontier Ω) :
    (Extension.field p x).1 * wallNormal dom x 0 +
      (Extension.field p x).2 * wallNormal dom x 1 = 0 := by
  obtain ⟨γ,hγ,hd,_,hw,hc,_⟩ := angular_curve dom
  obtain ⟨r,rfl⟩ := hc x hx
  obtain ⟨ρ,hs,_,_,hn⟩ := dom.wall_function
  have h (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (h0 : ∀ x ∈ frontier Ω, f x = 0) :
      (deriv γ r.val).1 * fderiv ℝ f (γ r.val) (1,0) +
        (deriv γ r.val).2 * fderiv ℝ f (γ r.val) (0,1) = 0 := by
    have eq : f ∘ γ =ᶠ[𝓝 r.val] fun _ => 0 :=
      Eventually.of_forall (fun t => h0 _ (hw t))
    have he := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r.val
      (hγ.differentiable (by simp) _).hasDerivAt).unique
      ((hasDerivAt_const r.val (0:ℝ)).congr_of_eventuallyEq eq)
    rw [clm_apply_coordinates] at he
    exact he
  rw [← (hn _ hx).2,gradient_zero,gradient_one]
  exact det_zero (hd r.val) (h p hp hz) (h ρ hs fun y hy => (hn y hy).1)

theorem tangent {D : Data Ω} (he : Euler dom Y D 0 S) {V : ℝ → Plane → Plane}
    (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (hu : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) :
    WallFlow.Tangent dom S V := by
  intro t ht x hx
  obtain ⟨q,hq⟩ := (he _ ht).1
  have hv' := hu _ ht
  rw [← hq] at hv'
  obtain ⟨f,hf⟩ := q.property
  obtain ⟨p,hp,hz,_,hp'⟩ := dom.smooth_stream hf.1 hf.2.2.2.symm
  have hvel : Extension.field p =ᵐ[volume.restrict Ω] V t := by
    filter_upwards [hp',hv'] with y hy h
    rw [Function.comp_apply] at hy
    rw [SmoothTrace.field_eq,← hy]
    exact h
  have hf' := (Extension.field_smooth hp).continuous
  have hw := (smooth_slice hv t).continuous
  have e := (Measure.eqOn_open_of_ae_eq hvel dom.isOpen hf'.continuousOn
    hw.continuousOn).closure hf' hw hx.1
  rw [← e]
  exact stream_tangent dom hp hz x hx

end Planar.Interior.WallEvolution
