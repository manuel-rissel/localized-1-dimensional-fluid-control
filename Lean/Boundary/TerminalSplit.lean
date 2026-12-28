module
public import Boundary.DrivenComparison

/-!
# Splitting the terminal error

Subtract the solution driven by the prescribed force with zero initial
data. Its norm and the scaled reversal trace are estimated separately.
The remaining error compares the homogeneous solution plus the inflow
with the target. Inserting smooth comparison data leaves one spatial
square integral.
-/

@[expose] public section
namespace LocalizedBoundary
open Set Spatial MeasureTheory

theorem terminal_split {Ω : Set Plane} (hb : Bornology.IsBounded Ω)
    (K : Scalar Ω →L[ℝ] H Ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (δ β : ℝ), 0 < δ → 0 ≤ β →
      ∀ z v f b y : Scalar Ω, (∀ᵐ x ∂volume.restrict Ω, |b x| ≤ β) →
        ‖K (z + f - δ⁻¹ • b) - K y‖ ≤
          C * (‖v‖ + δ⁻¹ * β) + C * ‖z - v + f - y‖ := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let u : Scalar Ω := Lp.const 2 (volume.restrict Ω) (1 : ℝ)
  let C := max 1 (max ‖K‖ (‖K‖ * ‖u‖))
  have hK : ‖K‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hKu : ‖K‖ * ‖u‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro δ β hδ hβ z v f b y h
  have hn : ‖b‖ ≤ β * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h,Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)] with x hx he
    simpa only [u,he,Function.const_apply,norm_one,mul_one,Real.norm_eq_abs] using hx
  rw [← map_sub,show z + f - δ⁻¹ • b - y = (v - δ⁻¹ • b) + (z - v + f - y) by abel,
    map_add]
  apply (norm_add_le _ _).trans
  refine add_le_add ((K.le_opNorm _).trans ?_)
    ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)))
  apply (mul_le_mul_of_nonneg_left (norm_sub_le v (δ⁻¹ • b)) (norm_nonneg K)).trans
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),mul_add,mul_add C]
  apply add_le_add (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  calc
    ‖K‖ * (δ⁻¹ * ‖b‖) ≤ ‖K‖ * (δ⁻¹ * (β * ‖u‖)) := by gcongr
    _ = (‖K‖ * ‖u‖) * (δ⁻¹ * β) := by ring
    _ ≤ C * (δ⁻¹ * β) := mul_le_mul_of_nonneg_right hKu (by positivity)

theorem terminal_approx {Ω : Set Plane} (z v f y h k : Scalar Ω) :
    ‖z - v + f - y‖ ≤ ‖z - v - h‖ + ‖k - y‖ +
      Real.sqrt (∫ x in Ω, ((h + f - k : Scalar Ω) x)^2) := by
  have he : ‖h + f - k‖^2 = ∫ x in Ω, ((h + f - k : Scalar Ω) x)^2 := by
    simp only [Lp.norm_sq_eq_integral_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [← he,Real.sqrt_sq (norm_nonneg _),
    show z - v + f - y = (z - v - h + (k - y)) + (h + f - k) by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

end LocalizedBoundary
