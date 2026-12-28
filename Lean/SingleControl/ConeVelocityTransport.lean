module
public import SingleControl.ConeVelocities

/-! # The drift for arbitrary bounded space-time velocities -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 480000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}



variable {Z : ℝ → H Ω} {L : ℝ → Scalar Ω →L[ℝ] H Ω}

private theorem compose_pair {E J D : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : E →L[ℝ] J) (d : E →L[ℝ] D) (U : J →L[ℝ] J)
    (L : ℝ → D →L[ℝ] J)
    (ha : ∀ z, AEStronglyMeasurable (fun t => L t z) (time T))
    (hb : ∀ᵐ t ∂time T, ∀ z, ‖L t z‖ ≤ M * ‖z‖) :
    ∃ B : Lp E 2 (time T) →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (time T),
      ∀ w, ∀ᵐ t ∂time T, ∀ z, B w t z = -⟪e z,U (L t (d (w t)))⟫_ℝ := by
  obtain ⟨A,hA⟩ := time_multiplier ha hb
  let F := (testPair e).comp (-U)
  refine ⟨(lift T F).comp (A.comp (lift T d)),fun w => ?_⟩
  filter_upwards [lift_ae F (A (lift T d w)),hA (lift T d w),lift_ae d w]
    with t h₁ h₂ h₃
  intro z
  change lift T F (A (lift T d w)) t z = _
  rw [h₁,h₂,h₃,← inner_neg_right]
  rfl

def Transported (B : V Ω T →L[ℝ] Load Ω T)
    (L : ℝ → Scalar Ω →L[ℝ] H Ω) : Prop :=
  ∀ w, ∀ᵐ t ∂time T, ∀ z, B w t z =
    -⟪val Ω z,turnField Ω (L t (curl Ω (w t)))⟫_ℝ

theorem Multiplies.transport (hl : Multiplies T Z L) (hz : Velocity T M Z) (ho : IsOpen Ω) :
    ∃ B : V Ω T →L[ℝ] Load Ω T, Transported B L :=
  compose_pair (val Ω) (curl Ω) (turnField Ω) L (hl.orbit hz ho) (hl.bound hz)

private theorem rotated_norm (g : H Ω) : ‖turnField Ω g‖ = ‖g‖ := by
  have he : ‖turnField Ω g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,turnField_inner,real_inner_self_eq_norm_sq]
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

theorem Transported.bounded (ht : Transported B L) (hl : Multiplies T Z L)
    (hz : Velocity T M Z) (hM : 0 ≤ M) : Bounded B (M * ‖curl Ω‖) := by
  intro w
  filter_upwards [ht w,hl.bound hz] with t he hb
  intro z
  rw [he,abs_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [rotated_norm,mul_comm ‖val Ω z‖,mul_assoc M]
  exact mul_le_mul_of_nonneg_right ((hb _).trans
    (mul_le_mul_of_nonneg_left ((curl Ω).le_opNorm _) hM)) (norm_nonneg _)

/-- The bounded-velocity term with no temporal regularity assumption
beyond measurability of the L²-valued field. -/
theorem Velocity.transport (hz : Velocity T M Z) (hM : 0 ≤ M) (ho : IsOpen Ω) :
    ∃ L B, Multiplies T Z L ∧ Transported (T := T) B L ∧ Bounded B (M * ‖curl Ω‖) := by
  refine hz.spatial.elim ?_
  intro L hl
  refine (hl.transport hz ho).elim ?_
  exact fun B ht => ⟨L,B,hl,ht,ht.bounded hl hz hM⟩
end SingleControl.Cone.Rough
