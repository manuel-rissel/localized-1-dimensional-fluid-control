module

public import SingleControl.Theorems.AuxiliaryJoint
public import SingleControl.EnergyStress

/-! # Variation of the integrated spatial Jacobian norm -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.SmoothReturn Energy
open scoped Topology ContDiff

variable {K : Set Plane} {w J : Plane → Plane} {N M δ s t : ℝ}

def gradient (K : Set Plane) {u : Plane → Plane} (hu : ContDiff ℝ ∞ u) :
    C(K,Vec →L[ℝ] Vec) := by
  have hc := hu.continuous_fderiv (by simp)
  exact ⟨fun x => gradientOperator u x,by unfold gradientOperator; fun_prop⟩

def distortion : ℝ :=
  ‖vectorEquiv.toContinuousLinearMap‖ * ‖vectorEquiv.symm.toContinuousLinearMap‖

theorem distortion_nonneg : 0 ≤ distortion := by unfold distortion; positivity

variable [CompactSpace K]

theorem gradient_least (hw : ContDiff ℝ ∞ w) :
    IsLeast {a : ℝ | 0 ≤ a ∧ ∀ x ∈ K, ‖gradientOperator w x‖ ≤ a}
      ‖gradient K hw‖ := by
  refine ⟨⟨norm_nonneg (gradient K hw),fun x hx => (gradient K hw).norm_coe_le_norm ⟨x,hx⟩⟩,?_⟩
  exact fun a ha => ((gradient K hw).norm_le ha.1).mpr fun x => ha.2 x x.property

theorem gradient_bound (hJ : ContDiff ℝ ∞ J) (hN : 0 ≤ N)
    (hb : ∀ x ∈ K, Through 2 J x N) : ‖gradient K hJ‖ ≤ distortion * N := by
  refine ((gradient K hJ).norm_le (mul_nonneg distortion_nonneg hN)).mpr fun x => ?_
  let A := vectorEquiv.toContinuousLinearMap
  let B := vectorEquiv.symm.toContinuousLinearMap
  let L := fderiv ℝ J x.val
  change ‖A.comp (L.comp B)‖ ≤ ‖A‖ * ‖B‖ * N
  rw [mul_assoc, mul_comm ‖B‖]
  exact (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((L.opNorm_comp_le B).trans (mul_le_mul_of_nonneg_right
      (derivative_bound (by decide) (hb _ x.property)) (norm_nonneg _))) (norm_nonneg _))

theorem gradient_change (hw : ContDiff ℝ ∞ w) (hJ : ContDiff ℝ ∞ J)
    (hN : 0 ≤ N) (hb : ∀ x ∈ K, Through 2 J x N) :
    |‖gradient K (hw.sub hJ)‖ - ‖gradient K hw‖| ≤ distortion * N := by
  have he : gradient K (hw.sub hJ) = gradient K hw - gradient K hJ := by
    ext x v : 2
    change gradientOperator (w-J) x v = gradientOperator w x v - gradientOperator J x v
    simp only [gradientOperator,
      fderiv_sub (hw.differentiable (by simp) _) (hJ.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply,sub_apply,map_sub]
  refine (abs_norm_sub_norm_le (gradient K (hw.sub hJ)) (gradient K hw)).trans ?_
  rw [he,sub_right_comm,sub_self,zero_sub,norm_neg (gradient K hJ)]
  exact gradient_bound hJ hN hb

variable {D u : ℝ → Plane → Plane}

private theorem norm_cont {A B : Type} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup B] {f : ℝ → C(A,B)} (hf : Continuous f) :
    Continuous (fun t => ‖f t‖) := hf.norm

theorem gradient_continuous (K : Set Plane) [CompactSpace K] (hu : Smooth u) :
    Continuous (fun t => ‖gradient K (slice hu t)‖) := by
  have hc : Continuous (fun p : ℝ × Plane => gradientOperator (u p.1) p.2) := by
    have h := (spatial_joint hu).continuous
    unfold gradientOperator
    fun_prop
  have hc' : Continuous (fun t => gradient K (slice hu t)) :=
    ContinuousMap.continuous_of_continuous_uncurry (fun t => gradient K (slice hu t))
      (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  exact norm_cont hc'

theorem corrected_joint (hu : Smooth u) (hd : Smooth D) (s : ℝ) :
    Smooth (fun r => u r - primitive D s r) :=
  hu.sub (primitive_joint hd s)

theorem gradient_integral (hu : Smooth u) (hd : Smooth D) (hst : s ≤ t)
    (hδ : t-s ≤ δ) (hM : 0 ≤ M) (hb : ∀ x ∈ K, ∀ r ∈ Icc s t, Through 2 (D r) x M) :
    |(∫ r in s..t, ‖gradient K (slice (corrected_joint hu hd s) r)‖) -
      ∫ r in s..t, ‖gradient K (slice hu r)‖| ≤ distortion * (δ*M) * (t-s) := by
  rw [← intervalIntegral.integral_sub
    ((gradient_continuous K (corrected_joint hu hd s)).intervalIntegrable _ _)
    ((gradient_continuous K hu).intervalIntegrable _ _), ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hst)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  rw [uIoc_of_le hst] at hr
  rw [Real.norm_eq_abs]
  exact gradient_change (slice hu r) (slice (primitive_joint hd s) r)
    (mul_nonneg ((sub_nonneg.mpr hst).trans hδ) hM) fun x hx =>
      primitive_through hd hM (hb x hx) le_rfl hr.1.le hr.2
        (by linarith [hr.2])

end SingleControl.Theorems.Auxiliary
