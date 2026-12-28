module
public import Boundary.BackgroundAction

/-!
# Momentum after subtracting the background

The mixed and pure background stresses enter the new body force.
The remaining two terms are total time derivatives, one for each
amplitude multiplied by the time test.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

theorem Action.residual_add {Ω : Set Plane} {A B : Background Ω}
    (m : Action A) (n : Action B) (ν : ℝ) (α β : ℝ → ℝ) (t : ℝ)
    (v j : H1 Ω) (hj : j.val = α t • A.j.val + β t • B.j.val + v.val)
    (f : H Ω) {φ : Plane → Vec} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (χ : ℝ → ℝ) :
    (∫ x in Ω, residual ν (j.val 0) j f φ χ t x) =
      (∫ x in Ω, residual ν (v.val 0) v
        (f + m.load n ν (α t) (β t) (deriv α t) (deriv β t) v) φ χ t x) -
      ((deriv χ t * α t + χ t * deriv α t) * forcePair (A.j.val 0) φ +
       (deriv χ t * β t + χ t * deriv β t) * forcePair (B.j.val 0) φ) := by
  obtain ⟨F,V,C,hF,hV,hC⟩ := pair_forms (Ω := Ω) hφ hk
  obtain ⟨hm,hm',hL⟩ := m.pair φ hφ hk hs
  obtain ⟨hn,hn',hK⟩ := n.pair φ hφ hk hs
  rw [residual_pair ν j f hφ hk,residual_pair ν v _ hφ hk,hj]
  simp only [← hF,← hV,← hC,load,offset,mixed,PiLp.add_apply,PiLp.smul_apply,
    add_apply,smul_apply,map_add,map_sub,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  simp only [hF,hV,hC,hm,hm',hL,hn,hn',hK]
  ring

end LocalizedBoundary
