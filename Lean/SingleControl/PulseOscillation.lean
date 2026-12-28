module

public import SingleControl.PulseSampled
public import Boundary.Translation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A translation average controlling motion of the old fluid

Use squares centered at the evaluation point. If two points have distance
at most h, the square of radius h about one is contained in the square of
radius 2h about the other. Integrating these comparisons uses only the
translation bound for smooth Dirichlet tests and preservation of area.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Motion
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial

variable {h : ℝ} {q : Plane → ℝ} {A Ω : Set Plane}

def cube (h : ℝ) : Set Plane := Icc (-h) h ×ˢ Icc (-h) h

lemma cube_compact (h : ℝ) : IsCompact (cube h) := isCompact_Icc.prod isCompact_Icc

lemma cube_mem {y : Plane} : y ∈ cube h ↔ ‖y‖ ≤ h := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
  rfl

lemma cube_volume (hh : 0 < h) : volume.real (cube h) = 4*h^2 := by
  have he : (volume (Icc (-h) h)).toReal = 2*h := by
    change volume.real (Icc (-h) h) = _
    rw [volume_real_Icc,max_eq_left (by linarith)]
    ring
  rw [Measure.real,cube,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,ENNReal.toReal_mul,he]
  ring

def osc (q : Plane → ℝ) (h : ℝ) (x : Plane) :=
  ∫ y in cube h, (q (x-y)-q x)^2

lemma osc_nn (q : Plane → ℝ) (h : ℝ) (x : Plane) : 0 ≤ osc q h x :=
  integral_nonneg (fun _ => sq_nonneg _)

private lemma joint (hq : Continuous q) (ha : IsCompact A) (h : ℝ) :
    Integrable (Function.uncurry (fun x y => (q (x-y)-q x)^2))
      ((volume.restrict A).prod (volume.restrict (cube h))) := by
  rw [Measure.prod_restrict]
  exact (show Continuous (Function.uncurry (fun x y : Plane => (q (x-y)-q x)^2)) by
    unfold Function.uncurry
    fun_prop).continuousOn.integrableOn_compact (ha.prod (cube_compact h))

lemma osc_integrable (hq : Continuous q) (ha : IsCompact A) (h : ℝ) :
    IntegrableOn (osc q h) A := (joint hq ha h).integral_prod_left

private lemma shift_sq (hq : Continuous q) (k : HasCompactSupport q) (y : Plane) :
    Integrable (fun x => (q (x-y)-q x)^2) := by
  have : (volume : Measure Plane).IsAddRightInvariant := by
    change Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have hi : Integrable (fun x => q x ^ 2) :=
    (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mp
      (hq.memLp_of_hasCompactSupport k)
  refine (((hi.comp_sub_right y).add hi).const_mul 2).mono'
    (show Continuous (fun x => (q (x-y)-q x)^2) by fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change _ ≤ 2*(q (x-y)^2+q x^2)
  nlinarith [sq_nonneg (q (x-y)+q x)]

theorem osc_bound (ha : IsCompact A) (hh : 0 < h)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x in A, osc q h x) ≤ 16*h^4*‖gradTest Ω q hq k‖^2 := by
  unfold osc
  rw [integral_integral_swap (joint hq.continuous ha h)]
  let F := fun y => ∫ x in A, (q (x-y)-q x)^2
  have he (y : Plane) (hy : y ∈ cube h) : ‖F y‖ ≤ 4*h^2*‖gradTest Ω q hq k‖^2 := by
    unfold F
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    refine (setIntegral_le_integral (shift_sq hq.continuous k y)
      (Eventually.of_forall fun _ => sq_nonneg _)).trans
      ((translation_bound q hq k hs y).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (cube_mem.mp hy) _) (by norm_num)) (sq_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (cube_compact h).measure_lt_top he).trans_eq ?_
  rw [cube_volume hh]
  ring

end SingleControl.Pulse.Cartesian.Motion
