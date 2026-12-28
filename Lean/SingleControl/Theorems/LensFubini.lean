module
public import SingleControl.Theorems.LensTensor

/-! # Integration over all displacements and all spatial points -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

variable {n : Plane} {s t A B : ℝ} {φ : Plane → ℝ}

local instance : (volume : Measure Plane).IsAddRightInvariant := by
  change Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def shifted (s : ℝ) (n : Plane) (t : ℝ) (φ : Plane → ℝ) (x p : Plane) :=
  density s n t p * φ (x-p)^2

def translated (s : ℝ) (n : Plane) (t : ℝ) (φ : Plane → ℝ) (x p : Plane) :=
  density s n t p * (φ (x-p)-φ x)^2

theorem shifted_integrable (hn : Planar.Overlap.sq n = 1) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (s t : ℝ) :
    Integrable (Function.uncurry (shifted s n t φ)) (volume.prod volume) := by
  have hh : Continuous (Function.uncurry (shifted s n t φ)) :=
    ((density_continuous s n t).comp continuous_snd).mul
      ((hφ.comp (continuous_fst.sub continuous_snd)).pow 2)
  have hi : Integrable (fun x => φ x ^ 2) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mp
      (hφ.memLp_of_hasCompactSupport hc)
  apply (integrable_prod_iff' hh.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun p => (hi.comp_sub_right p).const_mul (density s n t p),?_⟩
  have he (p : Plane) : (∫ x, ‖shifted s n t φ x p‖) =
      ‖density s n t p‖ * ∫ x, ‖φ x ^ 2‖ := by
    simp only [shifted,norm_mul,integral_const_mul]
    exact congrArg (‖density s n t p‖ * ·)
      (integral_sub_right_eq_self (fun x => ‖φ x ^ 2‖) p)
  simp only [Function.uncurry,he]
  exact (density_integrable hn s t).norm.mul_const _

theorem translated_integrable (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (Function.uncurry (translated s n t φ)) (volume.prod volume) := by
  have hi : Integrable (fun x => φ x ^ 2) :=
    (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mp
      (hφ.memLp_of_hasCompactSupport hc)
  have hj := (shifted_integrable hn hφ hc s t).add (hi.mul_prod (density_integrable hn s t))
  have hh : Continuous (Function.uncurry (translated s n t φ)) :=
    ((density_continuous s n t).comp continuous_snd).mul
      (((hφ.comp (continuous_fst.sub continuous_snd)).sub (hφ.comp continuous_fst)).pow 2)
  refine (hj.const_mul 2).mono' hh.aestronglyMeasurable ?_
  filter_upwards with v
  rcases v with ⟨x,p⟩
  change ‖density s n t p * (φ (x-p)-φ x)^2‖ ≤
    2 * (density s n t p * φ (x-p)^2 + φ x ^ 2 * density s n t p)
  have hd := density_nonneg hn ht hts p
  rw [Real.norm_of_nonneg (mul_nonneg hd (sq_nonneg _))]
  nlinarith only [mul_nonneg hd (sq_nonneg (φ (x-p)+φ x))]

theorem shifted_mass (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, ∫ p, shifted s n t φ x p) = scalarSq φ := by
  rw [integral_integral_swap (shifted_integrable hn hφ hc s t)]
  have he (p : Plane) : (∫ x, shifted s n t φ x p) = density s n t p * scalarSq φ := by
    unfold shifted
    rw [integral_const_mul]
    exact congrArg (density s n t p * ·)
      (integral_sub_right_eq_self (fun x => φ x ^ 2) p)
  simp only [he,integral_mul_const,density_mass hn ht hts,one_mul]

theorem translated_bound (hn : Planar.Overlap.sq n = 1) (ht : 0 < t) (hts : t < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, ∫ p, translated s n t φ x p) ≤ radius s t^2 * gradientSq φ := by
  have hi := translated_integrable hn ht hts hφ.continuous hc
  rw [integral_integral_swap hi]
  have hle (p : Plane) : (∫ x, translated s n t φ x p) ≤
      density s n t p * (radius s t^2 * gradientSq φ) := by
    unfold translated
    rw [integral_const_mul]
    by_cases hp : density s n t p = 0
    · rw [hp,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left ((translation_bound φ hφ hc p).trans
      (mul_le_mul_of_nonneg_right (in_lens hn ht hts hp) (gradientSq_nonneg _)))
      (density_nonneg hn ht hts p)
  refine (integral_mono hi.integral_prod_right ((density_integrable hn s t).mul_const _) hle).trans_eq ?_
  rw [integral_mul_const,density_mass hn ht hts,one_mul]

end SingleControl.Theorems.Lens
