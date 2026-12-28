module

public import Boundary.Translation
public import Planar.Overlap.Limit

/-! # Sharp L² estimate for Euclidean translations

We use the segment integration from Boundary.Translation, with the
two-dimensional Cauchy identity in the Euclidean metric. -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

def scalarSq (q : Plane → ℝ) : ℝ := ∫ x, q x ^ 2
def gradientSq (q : Plane → ℝ) : ℝ := ∫ x, ‖gradient q x‖^2

theorem scalarSq_nonneg (q : Plane → ℝ) : 0 ≤ scalarSq q :=
  integral_nonneg fun _ => sq_nonneg _

theorem gradientSq_nonneg (q : Plane → ℝ) : 0 ≤ gradientSq q :=
  integral_nonneg fun _ => sq_nonneg _

theorem gradient_sq (q : Plane → ℝ) (x : Plane) :
    ‖gradient q x‖ ^ 2 =
      (fderiv ℝ q x (1,0))^2 + (fderiv ℝ q x (0,1))^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, gradient_zero, gradient_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

theorem direction_sq (q : Plane → ℝ) (x y : Plane) :
    (fderiv ℝ q x (-y))^2 ≤ Planar.Overlap.sq y * ‖gradient q x‖^2 := by
  have h : y = y.1 • ((1,0) : Plane) + y.2 • ((0,1) : Plane) := by ext <;> simp
  rw [map_neg, neg_sq, gradient_sq]
  conv_lhs => rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold Planar.Overlap.sq
  nlinarith [sq_nonneg (y.1 * fderiv ℝ q x (0,1) - y.2 * fderiv ℝ q x (1,0))]

theorem segment_bound (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q) (x y : Plane) :
    (q (x-y) - q x)^2 ≤
      Planar.Overlap.sq y * ∫ t in Ioc (0:ℝ) 1, ‖gradient q (x - t • y)‖^2 := by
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
  have hineq (t : ℝ) : 2*d*r t ≤ d^2 + (Planar.Overlap.sq y) * g t := by
    have hn2 : (r t)^2 ≤ Planar.Overlap.sq y * ‖gradient q (x - t • y)‖^2 :=
      direction_sq q _ y
    unfold g
    nlinarith [sq_nonneg (d-r t)]
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuous_const.mul hr).intervalIntegrable 0 1)
    ((continuous_const.add (continuous_const.mul hg)).intervalIntegrable 0 1) (fun t _ => hineq t)
  simp only [Pi.mul_apply, Pi.add_apply] at he
  have hi' : Continuous (fun t => (Planar.Overlap.sq y) * g t) := continuous_const.mul hg
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hi'.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, one_smul] at he
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change d^2 ≤ Planar.Overlap.sq y * ∫ t in (0:ℝ)..1, g t
  linarith

theorem translation_bound (q : Plane → ℝ)
    (h : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q)
    (y : Plane) :
    (∫ x, (q (x-y) - q x)^2) ≤ Planar.Overlap.sq y * gradientSq q := by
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
    (hv.integral_prod_left.const_mul (Planar.Overlap.sq y))
    (Eventually.of_forall fun x => segment_bound q h x y)).trans ?_
  change (∫ x, (Planar.Overlap.sq y) * ∫ t in Ioc (0:ℝ) 1, v x t) ≤ _
  rw [integral_const_mul, integral_integral_swap hv]
  have he (t : ℝ) : (∫ x, v x t) = gradientSq q :=
    integral_sub_right_eq_self g (t • y)
  simp only [he, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul]
  exact le_rfl

end SingleControl.Theorems.Lens
