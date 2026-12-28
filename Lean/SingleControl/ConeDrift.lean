module
public import SingleControl.ConeSolve
public import Boundary.BoundedMultiplier
public import Boundary.SpectralVelocity

/-! # Prescribed spatial velocity directions with bounded time amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 720000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

private theorem multiplier {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℝ} (ha : AEStronglyMeasurable a (time T))
    (hb : ∀ᵐ t ∂time T, |a t| ≤ M) :
    ∃ L : Lp E 2 (time T) →L[ℝ] Lp E 2 (time T),
      ∀ w, ⇑(L w) =ᵐ[time T] fun t => a t • w t := by
  have hm : MemLp a ⊤ (time T) := memLp_top_of_bound ha M hb
  let A : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨A.holderL (time T) ⊤ 2 2 (hm.toLp a),fun w => ?_⟩
  filter_upwards [A.coeFn_holder (r := 2) (hm.toLp a) w,hm.coeFn_toLp] with t h₁ h₂
  exact h₁.trans (by rw [h₂]; rfl)

private theorem weighted_pair {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    {a : ℝ → ℝ} (ha : AEStronglyMeasurable a (time T))
    (hb : ∀ᵐ t ∂time T, |a t| ≤ M) (A D : E →L[ℝ] J) :
    ∃ B : Lp E 2 (time T) →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (time T),
      (∀ w, ∀ᵐ t ∂time T, ∀ z, |B w t z| ≤ M*‖D‖ * ‖w t‖ * ‖A z‖) ∧
      ∀ w, ∀ᵐ t ∂time T, ∀ z, B w t z = a t * ⟪A z,D (w t)⟫_ℝ := by
  obtain ⟨L,hL⟩ := multiplier (E := J) ha hb
  let Q := L.comp (lift T D)
  let B := (lift T (testPair A)).comp Q
  have he (w : Lp E 2 (time T)) : ∀ᵐ t ∂time T, ∀ z,
      B w t z = a t * ⟪A z,D (w t)⟫_ℝ := by
    filter_upwards [lift_ae (testPair A) (Q w),hL (lift T D w), lift_ae D w] with t hf hl hd
    intro z
    change lift T (testPair A) (Q w) t z = _
    rw [hf]
    change ⟪A z,L (lift T D w) t⟫_ℝ = _
    rw [hl,hd,inner_smul_right]
  refine ⟨B,?_,he⟩
  intro w
  filter_upwards [he w,hb] with t ht ht'
  intro z
  rw [ht,abs_mul]
  change |a t| * ‖⟪A z,D (w t)⟫_ℝ‖ ≤ _
  calc
    _ ≤ M * (‖A z‖ * (‖D‖ * ‖w t‖)) :=
      mul_le_mul ht' ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)))
        (norm_nonneg _) ((abs_nonneg _).trans ht')
    _ = _ := by ring

/-- The drift map for a fixed spatial multiplier in the curl, with a
bounded measurable time signal. No derivative in time is needed. -/
theorem drift {a : ℝ → ℝ} (ha : AEStronglyMeasurable a (time T))
    (hb : ∀ᵐ t ∂time T, |a t| ≤ M) (Y : Scalar Ω →L[ℝ] H Ω) :
    ∃ B : V Ω T →L[ℝ] Load Ω T,
      Bounded B (M * ‖Y.comp (curl Ω)‖) ∧
      ∀ w, ∀ᵐ t ∂time T, ∀ z : X Ω, B w t z =
        a t * ⟪val Ω z,Y (curl Ω (w t))⟫_ℝ := by
  exact weighted_pair ha hb (val Ω) (Y.comp (curl Ω))

end SingleControl.Cone.Rough
