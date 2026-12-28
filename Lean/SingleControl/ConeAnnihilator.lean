module
public import SingleControl.ConeLipschitz
public import Boundary.StreamJet

/-! # Tangential trace duals on the whole wall -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 360000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}


/-- The trace vanishes on tangent vectors determined by every smooth
defining function of the boundary. -/
def ZeroTau (Ω : Set Plane) (q : Plane → Vec) : Prop :=
  ∀ x ∈ frontier Ω, ∀ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ → ρ x = 0 →
    gradient ρ x ≠ 0 → (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) →
    ⟪q x,turn (gradient ρ x)⟫_ℝ = 0

/-- The dual of the tangential trace quotient of the vector Sobolev
space, expressed as an annihilator with the inherited dual norm.
This definition does not use fractional coordinates on the wall. -/
def Wall (Ω : Set Plane) : Submodule ℝ (H1 Ω →L[ℝ] ℝ) where
  carrier := {g | ∀ (j : H1 Ω) (q : Plane → Vec), ContDiff ℝ ∞ q →
    ⇑(j.val 0) =ᵐ[volume.restrict Ω] q → ZeroTau Ω q → g j = 0}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := by
    intro g h hg hh j q hq he hz
    rw [add_apply,hg j q hq he hz,hh j q hq he hz,add_zero]
  smul_mem' := by
    intro c g hg j q hq he hz
    rw [smul_apply,hg j q hq he hz,smul_zero]

def tangent (Ω : Set Plane) : X Ω →L[ℝ] H1 Ω :=
  (Submodule.inclusion (show X Ω ≤ H1 Ω from inf_le_left)).mkContinuous 1
    (by intro z; rw [one_mul]; exact le_rfl)

def pairing (Ω : Set Plane) : Wall Ω →L[ℝ] X Ω →L[ℝ] ℝ :=
  ((tangent Ω).precomp ℝ).comp (Wall Ω).subtypeL

theorem pairing_apply (g : Wall Ω) (z : X Ω) :
    pairing Ω g z = g.val (tangent Ω z) := rfl

theorem pairing_bound (g : Wall Ω) (z : X Ω) :
    |pairing Ω g z| ≤ ‖g‖ * ‖z‖ :=
  g.val.le_opNorm (tangent Ω z)

theorem pairing_off (g : Wall Ω) (z : X Ω) {q : Plane → Vec}
    (hq : ContDiff ℝ ∞ q) (he : ⇑(val Ω z) =ᵐ[volume.restrict Ω] q)
    (hk : tsupport q ⊆ Ω) : pairing Ω g z = 0 := by
  refine g.property (tangent Ω z) q hq he ?_
  intro x hx ρ _ _ _ _
  have hz : q x = 0 := Function.notMem_support.mp fun h =>
    disjoint_left.mp disjoint_interior_frontier
      (interior_maximal ((subset_tsupport q).trans hk) hq.continuous.isOpen_support h) hx
  rw [hz,inner_zero_left]

/-- The input functional depends only on the tangential component of
a smooth test. -/
theorem pairing_ext (g : Wall Ω) (z z' : X Ω) {q q' : Plane → Vec}
    (hq : ContDiff ℝ ∞ q) (hq' : ContDiff ℝ ∞ q')
    (he : ⇑(val Ω z) =ᵐ[volume.restrict Ω] q)
    (he' : ⇑(val Ω z') =ᵐ[volume.restrict Ω] q')
    (hz : ZeroTau Ω (q-q')) : pairing Ω g z = pairing Ω g z' := by
  rw [← sub_eq_zero,← map_sub]
  refine g.property (tangent Ω (z-z')) (q-q') (hq.sub hq') ?_ hz
  change ⇑(val Ω (z-z')) =ᵐ[volume.restrict Ω] q-q'
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (he.sub he')
end SingleControl.Cone.Rough
