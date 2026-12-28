module

public import SingleControl.PulseSubtractBalance
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Advective flux split during a pulse
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C t : ℝ} {s : Slot} {dom : Domain Ω Γ}
  {W P : ℝ → Scalar Ω} {R A : ℝ → H Ω}

variable {Q : ι → ℝ → Scalar Ω} {L R₀ : ι → ℝ → H Ω}

namespace Flux

variable {r z q : Scalar Ω} {Y V F : H Ω} {b : ℝ}

def Advects (dom : Domain Ω Γ) (r : Scalar Ω) (Y V : H Ω) (b : ℝ) (F : H Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω,
    F x = r x • (recover dom r x + Y x + b • V x)

def passive (s : Slot) (P : ℝ → Scalar Ω) (V : H Ω) (t : ℝ) :=
  s.signal t • term (P t) V

private theorem split_vector (a c b : ℝ) (u v y w : Vec) :
    (a + c) • ((u+v)+y+b • w) - b • (c • w) -
      (b • (a • w) + (a • v + c • (y+(u+v)))) = a • (u+y) := by
  simp only [add_smul,smul_add,smul_comm b a,smul_comm b c]
  abel

theorem Advects.during (a : Advects dom r Y V (s.signal t) F) (h : r = z + q)
    (hV : ∀ᵐ x ∂volume.restrict Ω, ‖V x‖ ≤ C) (hc : 0 ≤ C)
    (hv : Valid dom q z Y) :
    Advects dom z Y V 0 (F - s.signal t • term q V -
      (s.signal t • term z V + residual dom q z Y)) := by
  subst r
  have hz := (bounded z hc hV).1.ae
  have hq := (bounded q hc hV).1.ae
  filter_upwards [a,hv.pointwise,hz,hq,Lp.coeFn_add z q,
    Lp.coeFn_add (recover dom z) (recover dom q),Lp.coeFn_smul (s.signal t) (term q V),
    Lp.coeFn_smul (s.signal t) (term z V),
    Lp.coeFn_add (s.signal t • term z V) (residual dom q z Y),
    Lp.coeFn_sub F (s.signal t • term q V),
    Lp.coeFn_sub (F - s.signal t • term q V) (s.signal t • term z V + residual dom q z Y)]
    with x hx hr hz' hq' he hK h₁ h₂ h₃ h₄ h₅
  rw [h₅,Pi.sub_apply,h₄,Pi.sub_apply,hx,h₃,Pi.add_apply,h₁,Pi.smul_apply,h₂,Pi.smul_apply,
    hz',hq',hr,he,Pi.add_apply,map_add,hK,Pi.add_apply,zero_smul,add_zero]
  exact split_vector _ _ _ _ _ _ _

theorem Advects.convection (a : Advects dom z Y V 0 F) (l : VelocityInterpolation Ω K)
    (hY : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ C) (hc : 0 ≤ C)
    {u : X Ω} (hu : val Ω u = recover dom z) (w : X Ω) :
    ⟪F,testGradient w⟫_ℝ = convectionForm l u u w + ⟪term z Y,testGradient w⟫_ℝ := by
  have he : u = reconstruction dom.curl_bijective z := val_injective dom.isOpen hu
  have hcurl : curl Ω u = z := he ▸ curl_reconstruction dom.curl_bijective z
  have hp : ⇑(F-term z Y) =ᵐ[volume.restrict Ω] fun x => (curl Ω u) x • val Ω u x := by
    filter_upwards [a,(bounded z hc hY).1.ae,Lp.coeFn_sub F (term z Y)] with x h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂,zero_smul,add_zero,smul_add,add_sub_cancel_right,hcurl,hu]
  rw [dom.rotational_convection l u w _ hp,← turned w,turnField_inner,real_inner_comm
    (F-term z Y),inner_sub_left,sub_add_cancel]

end Flux
end SingleControl.Pulse.Cartesian
