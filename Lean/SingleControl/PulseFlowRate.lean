module

public import SingleControl.PulseFlowTrain
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The velocity test of the subtracted physical vorticity equation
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

/-- Green's formula with the boundary pairing expressed on velocity
tests. In the arclength formulation g is the vorticity trace paired
against the tangential trace of the test velocity. -/
def TracePair (z : Scalar Ω) (D : H Ω) (g : X Ω → ℝ) :=
  ∀ w, ⟪val Ω w,turnField Ω D⟫_ℝ + ⟪curl Ω w,z⟫_ℝ = g w

/-- The three ordinary terms are the force, wall load and background
transport. They are independent of the nonlinear flux. -/
def LinearLoad (z : Scalar Ω) (f Y : H Ω) (g : X Ω → ℝ) (G : X Ω →L[ℝ] ℝ) :=
  ∀ w, G w = ⟪val Ω w,f⟫_ℝ + g w - ⟪Flux.term z Y,testGradient w⟫_ℝ

theorem gradient_pair (D : H Ω) (w : X Ω) :
    ⟪D,testGradient w⟫_ℝ = ⟪val Ω w,turnField Ω D⟫_ℝ := by
  rw [← turned w,turnField_inner,real_inner_comm]

theorem force_pair (f : H Ω) (w : X Ω) :
    ⟪turnField Ω f,testGradient w⟫_ℝ = -⟪val Ω w,f⟫_ℝ := by
  rw [testGradient,inner_neg_right,turnField_inner,real_inner_comm]

theorem pulseField_sub (p : ι → Slot) (L G : ι → ℝ → H Ω) (t : ℝ) :
    pulseField p (fun i => L i - G i) t = pulseField p L t - pulseField p G t := by
  unfold pulseField
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t ∈ Flux.times (p i).stop (p i).r <;> simp [h]

theorem flow_rate (l : VelocityInterpolation Ω K) (v : V Ω T) (G : Load Ω T)
    {z : Scalar Ω} {F V Y R J D Hf f : H Ω} {g : X Ω → ℝ}
    (hc : 0 ≤ C) (hy : ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ C)
    (hv : val Ω (v t) = recover dom z)
    (ha : Flux.Advects dom z Y V 0 R)
    (hd : TracePair z D g) (hl : LinearLoad z f Y g (G t))
    (he : F - J = R + Hf - D + turnField Ω f) (w : X Ω) :
    -⟪F - J,testGradient w⟫_ℝ = rhs l 1 v G t w - ⟪Hf,testGradient w⟫_ℝ := by
  have h := velocityRHS_apply l 1 0 v t w
  have hcurl : curl Ω (v t) = z := by
    have h₁ : v t = reconstruction dom.curl_bijective z := val_injective dom.isOpen hv
    rw [h₁,curl_reconstruction]
  rw [Pi.zero_apply,inner_zero_right,one_mul,hcurl] at h
  have heq : rhs l 1 v G t w = 0-⟪curl Ω w,z⟫_ℝ-convectionForm l (v t) (v t) w+G t w :=
    congrArg (fun x => x+G t w) h
  rw [he,inner_add_left,inner_sub_left,inner_add_left,ha.convection l hy hc hv,
    force_pair,gradient_pair D w,heq,hl w,← hd w]
  abel

end SingleControl.Pulse.Cartesian
