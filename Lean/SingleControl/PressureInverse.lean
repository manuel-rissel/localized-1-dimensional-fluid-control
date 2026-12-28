module
public import Boundary.VelocityBasis
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.FiniteExponent
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Mean-zero potentials of square-integrable fields -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

theorem left_inverse {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (G : X →L[ℝ] Y) (C : ℝ≥0) (h : ∀ x, ‖x‖ ≤ C * ‖G x‖) :
    ∃ A : Y →L[ℝ] X, ∀ x, A (G x) = x := by
  have hl := G.antilipschitz_of_bound h
  let M := G.toLinearMap.range
  have hm : IsComplete (M : Set Y) := hl.isComplete_range G.uniformContinuous
  let : CompleteSpace M := hm.completeSpace_coe
  have hi : Function.Injective G.rangeRestrict := fun _ _ he => hl.injective (congrArg Subtype.val he)
  have hs : Function.Surjective G.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := ContinuousLinearEquiv.ofBijective G.rangeRestrict (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨e.symm.toContinuousLinearMap.comp M.orthogonalProjectionOnto,fun x => ?_⟩
  change e.symm (M.orthogonalProjectionOnto (e x).val) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e.symm_apply_apply]

variable [IsFiniteMeasure (domainMeasure 2 D)]

theorem mean_bound (C : ℝ≥0) (h : ∀ U : H¹(D), ‖subtractMean U‖ ≤ C * ‖∇ U‖)
    (u : H¹(D)) (hu : wkpIntegralCLM u = 0) :
    ‖u‖ ≤ ((C + 2 : ℝ≥0) : ℝ) * ‖∇ u‖ := by
  have havg : (⨍ x, wkpBaseCoordinateCLM u x ∂domainMeasure 2 D) = 0 := by
    rw [average_eq, ← wkpIntegralCLM_apply,hu,smul_zero]
  have heq : wkpBaseCoordinateCLM (subtractMean u) = wkpBaseCoordinateCLM u := by
    apply Lp.ext
    filter_upwards [subtractMean_base_ae u] with x hx
    simpa only [havg,sub_zero] using hx
  have hm := (wkpBaseCoordinateCLM_norm_le (subtractMean u)).trans (h u)
  rw [heq] at hm
  refine (norm_le_base_add_gradient u).trans ?_
  push_cast
  rw [add_mul]
  exact add_le_add_left hm _


theorem inverse_of_bound (C : ℝ≥0)
    (h : ∀ U : H¹(D), ‖subtractMean U‖ ≤ C * ‖∇ U‖) :
    ∃ P : Lp Vec 2 (domainMeasure 2 D) →L[ℝ] H¹(D),
      (∀ F, wkpIntegralCLM (P F) = 0) ∧ ∀ u : H¹(D), ∇ (P (∇ u)) = ∇ u := by
  let K := (wkpIntegralCLM (p := 2) (Ω := D)).ker
  have : CompleteSpace K :=
    (wkpIntegralCLM (p := 2) (Ω := D)).isClosed_ker.completeSpace_coe
  let nk : NormedSpace ℝ K := Submodule.normedSpace K
  let G : K →L[ℝ] Lp Vec 2 (domainMeasure 2 D) := wkpGradientCLM.comp K.subtypeL
  obtain ⟨A,hA⟩ := @left_inverse K (Lp Vec 2 (domainMeasure 2 D)) _ nk _ _ _ G (C+2) (fun x => mean_bound C h x.val x.property)
  refine ⟨K.subtypeL.comp A,fun F => (A F).property,fun u => ?_⟩
  let v : K := ⟨subtractMean u,wkpIntegralCLM_subtractMean u⟩
  have he : G v = ∇ u := wkpGradientCLM_subtractMean u
  change G (A (∇ u)) = ∇ u
  rw [← he,hA]

end SingleControl.Pressure

