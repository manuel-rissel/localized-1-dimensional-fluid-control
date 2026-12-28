module
public import Boundary.TerminalSplit

/-!
# A common constant for terminal approximation

Choose the reconstruction constant before fixing the accuracy. The
two perturbations of the initial datum enter three times altogether
by contraction and the triangle inequality. Their cost is absorbed
into the prescribed tolerance.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem terminal_constant {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    (K : Scalar Ω →L[ℝ] H Ω) (C₀ : ℝ) :
    ∃ C : ℝ, C₀ ≤ C ∧ 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      ∀ (δ β : ℝ), 0 < δ → 0 ≤ β → ∀ (z v i o y h k x x₀ q : Scalar Ω),
        (∀ᵐ x ∂volume.restrict Ω, |o x| ≤ β) →
        ‖z - v - h‖ ≤ ‖x - q‖ → ‖k - y‖ ≤ ‖q - x₀‖ →
        ‖x - x₀‖ < ε → ‖x₀ - q‖ < ε →
        ‖K (z + i - δ⁻¹ • o) - K y‖ ≤ η + C * (‖v‖ + δ⁻¹ * β) +
          C * Real.sqrt (∫ x in Ω, ((h + i - k : Scalar Ω) x)^2) := by
  obtain ⟨B, hB, hs⟩ := terminal_split hb K
  let C := max C₀ B
  have hBC : B ≤ C := le_max_right _ _
  have hC : 0 < C := zero_lt_one.trans_le (hB.trans hBC)
  refine ⟨C, le_max_left _ _, hB.trans hBC, ?_⟩
  intro η hη
  let ε := η / (3 * C)
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro δ β hδ hβ z v i o y h k x x₀ q ho hz hk hx hq
  have herror : ‖z - v - h‖ + ‖k - y‖ ≤ 3 * ε := by
    have htriangle : ‖x - q‖ ≤ ‖x - x₀‖ + ‖x₀ - q‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - q)
    rw [norm_sub_rev q x₀] at hk
    linarith only [hx, hq, hz, hk, htriangle]
  have hcost : C * (‖z - v - h‖ + ‖k - y‖) ≤ η := by
    apply (mul_le_mul_of_nonneg_left herror hC.le).trans_eq
    rw [← mul_assoc, mul_comm C, mul_div_cancel₀ _ (by positivity : 3 * C ≠ 0)]
  refine (hs δ β hδ hβ z v i o y ho).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hBC (by positivity : 0 ≤ ‖v‖ + δ⁻¹ * β)
  have h₂ := (mul_le_mul_of_nonneg_right hBC (norm_nonneg (z - v + i - y))).trans
    (mul_le_mul_of_nonneg_left (terminal_approx z v i y h k) hC.le)
  linarith only [hcost, h₁, h₂]

end LocalizedBoundary
