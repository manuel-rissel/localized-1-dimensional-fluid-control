module
public import SingleControl.ConeDrift

/-! # The harmonic transport term tested against a stream field -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 210000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

private theorem rotated_pair (L : Scalar Ω →L[ℝ] H Ω) (s : ℝ) (g : H Ω) (ω : Scalar Ω) :
    s * ⟪turnField Ω g,(-((turnField Ω).comp L)) ω⟫_ℝ = -(s * ⟪g,L ω⟫_ℝ) := by
  change s * ⟪turnField Ω g,-turnField Ω (L ω)⟫_ℝ = _
  rw [inner_neg_right,turnField_inner,mul_neg]

private theorem turned {a : ℝ → ℝ} (ha : AEStronglyMeasurable a (time T))
    (hb : ∀ᵐ t ∂time T, |a t| ≤ M) (L : Scalar Ω →L[ℝ] H Ω) :
    ∃ (B : V Ω T →L[ℝ] Load Ω T) (N : ℝ),
      Bounded B N ∧ ∀ w, ∀ᵐ t ∂time T, ∀ z : X Ω, ∀ g : H Ω,
        val Ω z = turnField Ω g → B w t z =
          -(a t * ⟪g,L (curl Ω (w t))⟫_ℝ) := by
  let D : Scalar Ω →L[ℝ] H Ω := -((turnField Ω).comp L)
  refine (drift ha hb D).elim ?_
  intro B he
  refine ⟨B,M * ‖D.comp (curl Ω)‖,he.1,?_⟩
  intro w
  filter_upwards [he.2 w] with t ht
  intro z g hg
  rw [ht,hg]
  exact rotated_pair L (a t) g (curl Ω (w t))

/-- A bounded spatial velocity and a bounded measurable amplitude
give the linear term in the velocity equation. At a test of the form
$J\nabla\psi$ the pairing is exactly the negative pairing of
$\nabla\psi$ with $a(t)(\operatorname{curl}v)Y$. -/
theorem transport {a : ℝ → ℝ} (ha : AEStronglyMeasurable a (time T))
    (hb : ∀ᵐ t ∂time T, |a t| ≤ M) {Y : H Ω}
    (hy : ∃ C : ℝ, ∀ᵐ y ∂volume.restrict Ω, ‖Y y‖ ≤ C) :
    ∃ (L : Scalar Ω →L[ℝ] H Ω) (B : V Ω T →L[ℝ] Load Ω T) (N : ℝ),
      (∀ ω : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω, L ω y = ω y • Y y) ∧
      Bounded B N ∧ ∀ w, ∀ᵐ t ∂time T, ∀ z : X Ω, ∀ g : H Ω,
        val Ω z = turnField Ω g → B w t z =
          -(a t * ⟪g,L (curl Ω (w t))⟫_ℝ) := by
  refine (bounded_multiplier hy).elim ?_
  intro L hL
  refine (turned ha hb L).elim ?_
  intro B hB
  exact hB.elim fun N he => ⟨L,B,N,hL,he⟩

end SingleControl.Cone.Rough
