module
public import SingleControl.HigherEulerTriangle

/-! Product rule for a continuous test with continuous derivative and
an indefinite integral of an arbitrary Banach-valued L¹ function. -/

@[expose] public noncomputable section
namespace SingleControl.HigherEuler
open Set Filter MeasureTheory Function
open scoped Topology Interval InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {s t : ℝ} {u v f g : ℝ → E}

def Primitive (u f : ℝ → E) (S : ℝ) : Prop :=
  ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, (∫ r in s..t, f r) = u t - u s

variable {S : ℝ}

theorem parts_le (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (hst : s ≤ t)
    (hu : Continuous u) (hv : Continuous v) (hf : Continuous f) (hg : IntegrableOn g (Icc 0 S))
    (h₁ : Primitive u f S) (h₂ : Primitive v g S) :
    ⟪u t,v t⟫_ℝ - ⟪u s,v s⟫_ℝ =
      (∫ r in s..t, ⟪f r,v r⟫_ℝ) + ∫ r in s..t, ⟪u r,g r⟫_ℝ := by
  have hsub : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs.1 ht.2
  have hi := hg.mono_set hsub
  have he : (∫ r in s..t, ⟪f r,v r - v s⟫_ℝ) = ∫ r in s..t, ⟪u t - u r,g r⟫_ℝ := by
    refine Eq.trans ?_ ((triangle hst (hf.integrableOn_Icc) hi).trans ?_)
    · apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hst] at hr
      dsimp only
      rw [← h₂ s hs r (hsub hr),inner_right]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hi.mono_set (Icc_subset_Icc_right hr.2))
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hst] at hr
    dsimp only
    rw [inner_left (hf.intervalIntegrable _ _),h₁ r (hsub hr) t ht]
  have hfi : IntervalIntegrable (fun r => ⟪f r,v r⟫_ℝ) volume s t :=
    (hf.inner hv).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun r => ⟪u r,g r⟫_ℝ) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr (inner_cont_int hu hi)
  have hgt : IntervalIntegrable (fun r => ⟪u t,g r⟫_ℝ) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (inner_cont_int continuous_const hi)
  simp only [inner_sub_right,inner_sub_left] at he
  rw [intervalIntegral.integral_sub hfi ((hf.inner continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_sub hgt hgi,inner_left (hf.intervalIntegrable _ _),
    inner_right ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hi),
    h₁ s hs t ht,h₂ s hs t ht,inner_sub_left,inner_sub_right] at he
  linarith only [he]

theorem parts (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (hu : Continuous u) (hv : Continuous v) (hf : Continuous f) (hg : IntegrableOn g (Icc 0 S))
    (h₁ : Primitive u f S) (h₂ : Primitive v g S) :
    ⟪u t,v t⟫_ℝ - ⟪u s,v s⟫_ℝ =
      (∫ r in s..t, ⟪f r,v r⟫_ℝ) + ∫ r in s..t, ⟪u r,g r⟫_ℝ := by
  rcases le_total s t with hst | hst
  · exact parts_le hs ht hst hu hv hf hg h₁ h₂
  rw [intervalIntegral.integral_symm t s,
    intervalIntegral.integral_symm t s (f := fun r => ⟪u r,g r⟫_ℝ),← neg_add,
    ← parts_le ht hs hst hu hv hf hg h₁ h₂,neg_sub]

end SingleControl.HigherEuler
