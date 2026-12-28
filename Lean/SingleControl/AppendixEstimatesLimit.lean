module
public import SingleControl.AppendixEstimatesResolvent
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Strong convergence of regularization in the energy space. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates
open Set MeasureTheory Filter Metric
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {a b δ B C M V ε η : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (T : GelfandTriple (V := X) (H := Y))
open PDE.Analysis.Variational
variable [CompleteSpace X]

def dualized : X →L[ℝ] X :=
  (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    T.energyToDual

theorem dualized_apply (x y : X) :
    ⟪dualized T x,y⟫_ℝ = ⟪T.inclusion x,T.inclusion y⟫_ℝ :=
  InnerProductSpace.toDual_symm_apply (y := T.energyToDual x)

theorem dualized_dense : DenseRange (dualized T) := by
  change Dense (↑(dualized T).range : Set X)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  refine (Submodule.eq_bot_iff _).mpr (fun x hx => ?_)
  have h : ⟪dualized T x,x⟫_ℝ = 0 :=
    hx _ ((dualized T).range.le_topologicalClosure ⟨x,rfl⟩)
  rw [dualized_apply,inner_self_eq_zero] at h
  exact T.injective (h.trans T.inclusion.map_zero.symm)

theorem regular_identity (n : ℕ) (x : X) :
    regular T n (dualized T x) + weight n • regular T n x = dualized T x := by
  apply IsWeakSolution.unique (form T n) (form_coercive T n)
    (form T n (dualized T x)) _ (fun _ => rfl)
  intro v
  rw [map_add,map_smul,add_apply,smul_apply,
    form_apply,form_apply,form_apply,regular_eq,regular_eq,dualized_apply,smul_eq_mul]

theorem regular_tendsto (x : X) : Tendsto (fun n => regular T n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v,hv⟩ := (dualized_dense T).exists_dist_lt x (show 0 < ε/3 by positivity)
  have ht : Tendsto (fun n => weight n * ‖v‖) atTop (𝓝 0) := by
    simpa only [zero_mul,weight] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖v‖
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn
  let y := dualized T v
  have h₁ : dist (regular T n x) (regular T n y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact regular_contract T n _
  have h₂ : dist (regular T n y) y ≤ weight n * ‖v‖ := by
    have hh : regular T n y - y = -(weight n • regular T n v) := by
      have := regular_identity T n v
      change regular T n y + _ = y at this
      rw [eq_neg_iff_add_eq_zero,sub_add_eq_add_sub,this,sub_self]
    rw [dist_eq_norm,hh,norm_neg,norm_smul,Real.norm_of_nonneg (weight_pos n).le]
    exact mul_le_mul_of_nonneg_left (regular_contract T n _) (weight_pos n).le
  have h₃ : dist x y < ε/3 := hv
  refine (dist_triangle (regular T n x) (regular T n y) x).trans_lt ?_
  have h₄ := dist_triangle (regular T n y) y x
  rw [dist_comm y x] at h₄
  change weight n * ‖v‖ < ε/3 at hn
  linarith

end SingleControl.AppendixEstimates
