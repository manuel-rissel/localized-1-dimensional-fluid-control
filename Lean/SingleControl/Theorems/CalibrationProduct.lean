module
public import SingleControl.Theorems.CalibrationTensor
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Weak convergence of the full cell densities -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {L : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The coefficients need only converge in L². In particular one may use
moving parameters with sampled coefficients converging uniformly. -/
theorem wallTensor_tendsto {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}
    {w : ℕ → Wall L} {e : Wall L} {C : ℝ} (ψ : Wall L)
    (hu : Tendsto u atTop (𝓝 v)) (hb : ∀ᶠ i in atTop, ‖w i‖ ≤ C)
    (hw : ∀ φ : Wall L, Tendsto (fun i => ⟪w i,φ⟫_ℝ) atTop (𝓝 ⟪e,φ⟫_ℝ))
    (z : WallSpaceTime μ L) :
    Tendsto (fun i => ⟪wallTensor (u i) (ψ + w i),z⟫_ℝ) atTop
      (𝓝 ⟪wallTensor v (ψ + e),z⟫_ℝ) := by
  have h : Tendsto (fun i => wallTensor (u i - v) (ψ + w i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hv := (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const (‖ψ‖ + C)
    rw [zero_mul] at hv
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
    filter_upwards [hb] with i hi
    rw [wallTensor_norm]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl hi)) (norm_nonneg _)
  have h₀ := h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
  have h₁ := (hw ((wallTensor v).adjoint z)).const_add ⟪ψ,(wallTensor v).adjoint z⟫_ℝ
  simp only [← inner_add_left,ContinuousLinearMap.adjoint_inner_right,← map_add] at h₁
  simpa only [wallTensor_sub,inner_sub_left,inner_zero_left,sub_add_cancel,zero_add]
    using h₀.add h₁

end SingleControl.Calibration
