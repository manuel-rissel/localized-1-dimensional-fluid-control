module
public import SingleControl.Theorems.LensScalar
public import FlowAnalysis.GlobalVectorCalculus

/-! # The H² norms on zero-extended tests

The jet includes the value, two ordered first derivatives and four
ordered second derivatives. We sum the component energies for vectors. -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Lens
open Set Filter MeasureTheory Planar.Overlap
open FlowAnalysis.Concentration
open LocalizedBoundary.Spatial (gradient gradient_zero gradient_one continuous_gradient compact_gradient)
open scoped ContDiff Topology

open FlowAnalysis.PhysicalStress (directional directional_contDiff)
open FlowAnalysis.GlobalVectorCalculus (directional_commute)

variable {n : Plane} {s t A B : ℝ} {φ : Plane → ℝ}

def h2Norm (φ : Plane → ℝ) : ℝ :=
  Real.sqrt (∑ i : JetIndex, scalarSq (directionalWord (directions i) φ))

def h2Gradient (φ : Plane → ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin 2, ∑ i : JetIndex,
    scalarSq (directionalWord (directions i) (directional φ (axis a))))

theorem h2Norm_sq (φ : Plane → ℝ) :
    h2Norm φ ^ 2 = ∑ i : JetIndex, scalarSq (directionalWord (directions i) φ) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => scalarSq_nonneg _)

theorem directional_word (hφ : ContDiff ℝ ∞ φ) (vs : List Plane) (v : Plane) :
    directional (directionalWord vs φ) v = directionalWord vs (directional φ v) := by
  induction vs generalizing φ with
  | nil => rfl
  | cons w vs ih =>
    change directional (directionalWord vs (directional φ w)) v =
      directionalWord vs (directional (directional φ v) w)
    rw [ih (directional_contDiff hφ w), funext (directional_commute hφ v w)]

theorem gradient_components (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    gradientSq φ = ∑ a : Fin 2, scalarSq (directional φ (axis a)) := by
  have hi (v : Plane) : Integrable (fun x => directional φ v x ^ 2) := by
    have h := (directional_contDiff hφ v).continuous
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp
      (h.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v))
  unfold gradientSq scalarSq
  rw [Fin.sum_univ_two,← integral_add (hi _) (hi _)]
  exact integral_congr_ae (Eventually.of_forall fun x => gradient_sq φ x)

theorem h2Gradient_sq (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    h2Gradient φ ^ 2 = ∑ i : JetIndex, gradientSq (directionalWord (directions i) φ) := by
  unfold h2Gradient
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => scalarSq_nonneg _),Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gradient_components (contDiff_directionalWord hφ _) (hasCompactSupport_directionalWord hc _)]
  simp only [directional_word hφ]

theorem jet_error (hn : Planar.Overlap.sq n = 1) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (s t : ℝ) (j : Entry) (vs : List Plane) (x : Plane) :
    derivativeError vs (average s n t φ j) (target n φ j) x =
      (average s n t (directionalWord vs φ) j x - target n (directionalWord vs φ) j x)^2 := by
  have he : directionalWord vs (target n φ j) = target n (directionalWord vs φ) j :=
    directionalWord_smul_const hφ (projection n j) vs
  rw [derivativeError,average_derivative hn hc hφ,he,Real.norm_eq_abs,sq_abs]

theorem h2Distance_sq (F G : Entry → Plane → ℝ) :
    h2Distance F G ^ 2 =
      ∑ i : JetIndex, ∑ j : Entry, multiplicity j *
        ∫ x, derivativeError (directions i) (F j) (G j) x := by
  unfold h2Distance
  rw [Real.sq_sqrt]
  · simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (multiplicity_pos j).le (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _)

end SingleControl.Theorems.Lens
