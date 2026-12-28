module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Order.IntermediateValue

/-! # Crossing one prescribed level

The scalar case of endpoint matching admits a direct proof. Normalize the
Riesz vector, estimate the signed error on a segment and use the intermediate
value theorem. The chosen point lies in the original open error ball.
-/
@[expose] public noncomputable section
namespace SingleControl.Level

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An oriented unit normal to the hyperplane of a nonzero observation. -/
theorem normal [CompleteSpace E] {L : E →L[ℝ] ℝ} (hne : L ≠ 0) :
    ∃ e : E, ‖e‖ = 1 ∧ L e = ‖L‖ ∧ ∀ x : E, L x = 0 → inner ℝ e x = 0 := by
  let u := (toDual ℝ E).symm L
  have hu : ‖u‖ = ‖L‖ := (toDual ℝ E).symm.norm_map L
  have hL := norm_pos_iff.mpr hne
  refine ⟨‖L‖⁻¹ • u, ?_, ?_, ?_⟩
  · rw [norm_smul, hu, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hL.ne']
  · have hv : L u = ‖u‖ ^ 2 := by
      calc
        _ = inner ℝ u u := toDual_symm_apply.symm
        _ = _ := real_inner_self_eq_norm_sq _
    rw [map_smul, smul_eq_mul, hv, hu, sq, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  · intro x hx
    rw [real_inner_smul_left, show inner ℝ u x = L x from toDual_symm_apply, hx, mul_zero]

theorem error {L : E →L[ℝ] ℝ} (hne : L ≠ 0) {e : E} (he : L e = ‖L‖)
    (u v : E) (y : ℝ) :
    |(L u - L v) / L e - y| ≤ ‖u - v - y • e‖ := by
  have hp := norm_pos_iff.mpr hne
  have h := L.le_opNorm (u - v - y • e)
  rw [Real.norm_eq_abs, map_sub, map_sub, map_smul, smul_eq_mul, he] at h
  rw [he, div_sub' hp.ne', mul_comm ‖L‖ y, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm ‖_ - _ - _‖]
  exact h

/-- A continuous segment of attainable values crosses the level exactly. -/
theorem cross {L : E →L[ℝ] ℝ} (hne : L ≠ 0) {e : E} (hu : ‖e‖ = 1)
    (he : L e = ‖L‖) {ρ : ℝ} (hr : 0 < ρ) (v : E) (U : ℝ → E)
    (hc : ContinuousOn U (Icc (-ρ) ρ))
    (ha : ∀ y ∈ Icc (-ρ) ρ, ‖U y - v - y • e‖ < ρ) :
    ∃ y ∈ Icc (-ρ) ρ, L (U y) = L v ∧ ‖U y - v‖ < 2 * ρ := by
  let Φ := fun t => (L (U t) - L v) / L e
  have hΦ : ContinuousOn Φ (Icc (-ρ) ρ) :=
    ((L.continuous.comp_continuousOn hc).sub continuousOn_const).div_const _
  have h : ∀ y ∈ Icc (-ρ) ρ, |Φ y - y| < ρ :=
    fun y hy => (error hne he _ _ _).trans_lt (ha y hy)
  have hi : -ρ ≤ ρ := by linarith
  have hs : 0 ∈ Icc (Φ (-ρ)) (Φ ρ) := by
    have ha' := (abs_lt.mp (h (-ρ) (left_mem_Icc.mpr hi))).2
    have hb' := (abs_lt.mp (h ρ (right_mem_Icc.mpr hi))).1
    constructor <;> linarith
  obtain ⟨y, hy, hz⟩ := intermediate_value_Icc hi hΦ hs
  refine ⟨y, hy, sub_eq_zero.mp ?_, ?_⟩
  · exact (div_eq_zero_iff.mp hz).resolve_right (he ▸ (norm_pos_iff.mpr hne).ne')
  · have ht := norm_sub_le (U y - v - y • e) (-(y • e))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs] at ht
    linarith [ha y hy, abs_le.mpr hy]

/-- The radius is half the accuracy requested at the endpoint. Only the
family along the chosen normal needs to be continuous. -/
theorem match_one [CompleteSpace E] {L : E →L[ℝ] ℝ} (hne : L ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (v : E) (A : Set E)
    (approx : ∀ e : E, ‖e‖ = 1 → L e = ‖L‖ → (∀ x : E, L x = 0 → inner ℝ e x = 0) →
      ∃ U : ℝ → E, ContinuousOn U (Icc (-(ε/2)) (ε/2)) ∧
        ∀ y ∈ Icc (-(ε/2)) (ε/2), U y ∈ A ∧ ‖U y - v - y • e‖ < ε/2) :
    ∃ u ∈ A, L u = L v ∧ ‖u - v‖ < ε := by
  obtain ⟨e, hu, he, hker⟩ := normal hne
  obtain ⟨U, hc, ha⟩ := approx e hu he hker
  obtain ⟨y, hy, hz, hb⟩ := cross hne hu he (half_pos hε) v U hc (fun y hy => (ha y hy).2)
  exact ⟨_, (ha y hy).1, hz, by linarith⟩

end SingleControl.Level

