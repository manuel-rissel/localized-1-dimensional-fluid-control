module
public import SingleControl.Theorems.LensFubini

/-! # One scalar test and all three symmetric entries -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

variable {n : Plane} {s t A B : ℝ} {φ : Plane → ℝ}

theorem integrate_split (A B F : ℝ) {f g : Plane → ℝ} {u : Entry → Plane → ℝ}
    (hu : ∀ j, Integrable (u j)) (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x, A*B * (∑ j, multiplicity j * u j x) ≤
      (A+B) * (B * f x + A*F^2 * g x)) :
    A*B * (∑ j, multiplicity j * ∫ x, u j x) ≤
      (A+B) * (B * (∫ x, f x) + A*F^2 * ∫ x, g x) := by
  have hn : ∀ j ∈ (Finset.univ : Finset Entry),
      Integrable (fun x => multiplicity j * u j x) :=
    fun j _ => (hu j).const_mul _
  have hm := ((hf.const_mul B).add (hg.const_mul (A*F^2))).const_mul (A+B)
  have hl := (integrable_finsetSum _ hn).const_mul (A*B)
  have hh := integral_mono hl hm h
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_finsetSum _ hn,integral_const_mul,
    integral_add (hf.const_mul B) (hg.const_mul _)] at hh
  simpa only [integral_const_mul] using hh

theorem pointwise_bound (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hA : 0 ≤ A) (hB : 0 ≤ B) (x : Plane) :
    A*B * (∑ j, multiplicity j * (average s n t φ j x - target n φ j x)^2) ≤
      (A+B) * (B * (∫ p, translated s n t φ x p) +
        A*(radius s t^2/t^2)^2 * ∫ p, shifted s n t φ x p) := by
  have hv := hφ.comp (continuous_const (y := x) |>.sub continuous_id)
  have hi : ∀ j : Entry, Integrable (fun p => density s n t p * (term n t φ x j p)^2) :=
    fun j => weighted_integrable hn s t ((term_continuous hφ n t x j).pow 2)
  have hf : Integrable (translated s n t φ x) :=
    weighted_integrable hn s t (f := fun p => (φ (x-p)-φ x)^2) ((hv.sub continuous_const).pow 2)
  have hg : Integrable (shifted s n t φ x) :=
    weighted_integrable hn s t (f := fun p => φ (x-p)^2) (hv.pow 2)
  refine le_trans ?_ (integrate_split A B (radius s t^2/t^2) hi hf hg
    (weighted_tensor hn ht hts hA hB φ x))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (average_square hn ht hts hφ hc j x) (multiplicity_pos j).le)
      (mul_nonneg hA hB)

theorem scalar_bound (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A*B * (∑ j, multiplicity j * ∫ x, (average s n t φ j x - target n φ j x)^2) ≤
      (A+B) * (B * (radius s t^2 * gradientSq φ) +
        A*(radius s t^2/t^2)^2 * scalarSq φ) := by
  have hi : ∀ j, Integrable (fun x => (average s n t φ j x - target n φ j x)^2) := by
    intro j
    have h := derivativeError_integrable hn (ht.trans hts) hc hφ t j []
    unfold derivativeError at h
    simpa only [directionalWord,Real.norm_eq_abs,sq_abs] using h
  have hf : Integrable (fun x => ∫ p, translated s n t φ x p) :=
    (translated_integrable hn ht hts hφ.continuous hc).integral_prod_left
  have hg : Integrable (fun x => ∫ p, shifted s n t φ x p) :=
    (shifted_integrable hn hφ.continuous hc s t).integral_prod_left
  have hh := integrate_split A B (radius s t^2/t^2) hi hf hg
    (pointwise_bound hn ht hts hφ.continuous hc hA hB)
  rw [shifted_mass hn ht hts hφ.continuous hc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (translated_bound hn ht hts hφ hc) hB) le_rfl)
    (add_nonneg hA hB))

end SingleControl.Theorems.Lens
