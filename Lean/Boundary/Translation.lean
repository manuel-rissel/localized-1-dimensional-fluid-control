module

public import Boundary.Equation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Translation of a smooth test

Integrate the differential along each segment and apply the scalar
quadratic bound before using translation invariance of Lebesgue measure.
The constant accounts for the product norm on the source plane.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial
open MeasureTheory Set Filter
open scoped InnerProductSpace

theorem norm_direction (q : Plane → ℝ) (x y : Plane) :
    ‖fderiv ℝ q x y‖ ≤ 2 * ‖y‖ * ‖gradient q x‖ := by
  have hx : ‖fderiv ℝ q x (1,0)‖ ≤ ‖gradient q x‖ := by
    simpa only [gradient_zero] using PiLp.norm_apply_le (gradient q x) 0
  have hz : ‖fderiv ℝ q x (0,1)‖ ≤ ‖gradient q x‖ := by
    simpa only [gradient_one] using PiLp.norm_apply_le (gradient q x) 1
  have h : y = y.1 • ((1,0) : Plane) + y.2 • ((0,1) : Plane) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h₁ : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
  have h₂ : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
  exact (add_le_add (mul_le_mul h₁ hx (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul h₂ hz (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem segment_bound (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q) (x y : Plane) :
    (q (x-y) - q x)^2 ≤
      4 * ‖y‖^2 * ∫ t in Ioc (0:ℝ) 1, ‖gradient q (x - t • y)‖^2 := by
  let d := q (x-y) - q x
  let r := fun t : ℝ => fderiv ℝ q (x - t • y) (-y)
  let g := fun t : ℝ => ‖gradient q (x - t • y)‖^2
  have ht : Continuous (fun t : ℝ => x - t • y) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hr : Continuous r := ((h.continuous_fderiv (by simp)).comp ht).clm_apply continuous_const
  have hg : Continuous g := ((continuous_gradient h).comp ht).norm.pow 2
  have hi : (∫ t in (0:ℝ)..1, r t) = d := by
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => q (x - s • y)) (r t) t := by
      have hline : HasDerivAt (fun s : ℝ => x - s • y) (-y) t := by
        have hd := (hasDerivAt_const t x).sub ((hasDerivAt_id' t).smul_const y)
        rw [one_smul,zero_sub] at hd
        exact hd
      exact ((h.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
    simpa only [one_smul, zero_smul, sub_zero, d] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hr.intervalIntegrable 0 1)
  have hineq (t : ℝ) : 2*d*r t ≤ d^2 + (4*‖y‖^2) * g t := by
    have hn : ‖r t‖ ≤ 2 * ‖y‖ * ‖gradient q (x - t • y)‖ := by
      simpa [r] using norm_direction q (x - t • y) (-y)
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Real.norm_eq_abs, sq_abs] at hn2
    unfold g
    nlinarith [sq_nonneg (d-r t)]
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuous_const.mul hr).intervalIntegrable 0 1)
    ((continuous_const.add (continuous_const.mul hg)).intervalIntegrable 0 1) (fun t _ => hineq t)
  simp only [Pi.mul_apply, Pi.add_apply] at he
  have hi' : Continuous (fun t => (4 * ‖y‖^2) * g t) := continuous_const.mul hg
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hi'.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, one_smul] at he
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change d^2 ≤ 4 * ‖y‖^2 * ∫ t in (0:ℝ)..1, g t
  linarith

theorem grad_integral (Ω : Set Plane) (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x, ‖gradient q x‖^2) = ‖gradTest Ω q h k‖^2 := by
  have hoff (x : Plane) (hx : x ∉ Ω) : ‖gradient q x‖^2 = 0 := by
    have hz (v : Plane) : fderiv ℝ q x v = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ q x v)
        (fun h' => hx (hs (tsupport_fderiv_apply_subset ℝ v h')))
    simp [gradient,hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    ← real_inner_self_eq_norm_sq, gradTest, inner_ofTest]
  apply integral_congr_ae
  filter_upwards [((continuous_gradient h).memLp_of_hasCompactSupport
    (μ := volume.restrict Ω) (p := 2) (compact_gradient k)).coeFn_toLp] with x hx
  rw [ofTest, hx, real_inner_self_eq_norm_sq]

theorem translation_bound {Ω : Set Plane} (q : Plane → ℝ)
    (h : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω)
    (y : Plane) :
    (∫ x, (q (x-y) - q x)^2) ≤ 4 * ‖y‖^2 * ‖gradTest Ω q h k‖^2 := by
  have : (volume : Measure Plane).IsAddRightInvariant := by
    change Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let g := fun x => ‖gradient q x‖^2
  let v := fun (x : Plane) (t : ℝ) => g (x - t • y)
  have hg' : Integrable g := (memLp_two_iff_integrable_sq_norm
    (continuous_gradient h).aestronglyMeasurable).mp
      ((continuous_gradient h).memLp_of_hasCompactSupport (compact_gradient k))
  have hvc : Continuous (Function.uncurry v) :=
    ((continuous_gradient h).norm.pow 2).comp
      (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hv : Integrable (Function.uncurry v)
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    apply (integrable_prod_iff' hvc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => hg'.comp_sub_right (t • y), ?_⟩
    have he (t : ℝ) : (∫ x, ‖v x t‖) = ∫ x, ‖g x‖ :=
      integral_sub_right_eq_self (fun x => ‖g x‖) (t • y)
    simp only [Function.uncurry, he]
    exact integrable_const _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (hv.integral_prod_left.const_mul (4 * ‖y‖^2))
    (Eventually.of_forall fun x => segment_bound q h x y)).trans ?_
  change (∫ x, (4 * ‖y‖^2) * ∫ t in Ioc (0:ℝ) 1, v x t) ≤ _
  rw [integral_const_mul, integral_integral_swap hv]
  have he (t : ℝ) : (∫ x, v x t) = ‖gradTest Ω q h k‖^2 :=
    (integral_sub_right_eq_self g (t • y)).trans (grad_integral Ω q h k hs)
  simp only [he, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul]
  exact le_rfl

theorem translation_sq {Ω : Set Plane} (_ho : IsOpen Ω) (q : Plane → ℝ)
    (h : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω)
    (hg : ‖gradTest Ω q h k‖ ≤ 1) (y : Plane) :
    (∫ x, (q (x-y) - q x)^2) ≤ 4 * ‖y‖^2 := by
  refine (translation_bound q h k hs y).trans ?_
  exact mul_le_of_le_one_right (by positivity) (by nlinarith [norm_nonneg (gradTest Ω q h k)])

end LocalizedBoundary.Spatial
