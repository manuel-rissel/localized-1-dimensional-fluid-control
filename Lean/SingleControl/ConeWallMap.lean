module
public import SingleControl.ConeAnnihilator

/-! # The action of wall inputs on the tests -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}


/-- Use the Riesz representer in the physical H¹ space as coordinates
for a functional in the trace dual. -/
def dualInput (Ω : Set Plane) := InnerProductSpace.toDual ℝ (H1 Ω)

def TraceInput (Ω : Set Plane) (T : ℝ) (g : Lp (H1 Ω) 2 (time T)) : Prop :=
  ∀ᵐ t ∂time T, dualInput Ω (g t) ∈ Wall Ω

theorem dual_eval (g : H1 Ω) (z : X Ω) :
    dualInput Ω g (tangent Ω z) = ⟪tangent Ω z,g⟫_ℝ :=
  real_inner_comm (tangent Ω z) g

theorem dual_onto (g : Wall Ω) :
    ∃ u : H1 Ω, dualInput Ω u = g.val ∧ ‖u‖ = ‖g‖ := by
  let e := InnerProductSpace.toDual ℝ (H1 Ω)
  exact ⟨e.symm g.val,e.apply_symm_apply _,e.symm.norm_map _⟩

private theorem weighted_input {E J : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup J] [NormedSpace ℝ J]
    (T ν : ℝ) (A : E →L[ℝ] J →L[ℝ] ℝ) :
    ∃ L : Lp E 2 (time T) →L[ℝ] Lp (J →L[ℝ] ℝ) 2 (time T),
      ∀ g, ∀ᵐ t ∂time T, ∀ z, L g t z = ν * A (g t) z := by
  let D := ν • A
  refine ⟨lift T D,fun g => ?_⟩
  filter_upwards [lift_ae D g] with t ht
  intro z
  rw [ht]
  rfl

theorem wall_map (Ω : Set Plane) (T ν : ℝ) :
    ∃ L : Lp (H1 Ω) 2 (time T) →L[ℝ] Load Ω T,
      ∀ g, ∀ᵐ t ∂time T, ∀ z, L g t z = ν * ⟪tangent Ω z,g t⟫_ℝ :=
  weighted_input (E := H1 Ω) (J := X Ω) T ν (testPair (tangent Ω))

def wallMap (Ω : Set Plane) (T ν : ℝ) :=
  (wall_map Ω T ν).choose
end SingleControl.Cone.Rough
