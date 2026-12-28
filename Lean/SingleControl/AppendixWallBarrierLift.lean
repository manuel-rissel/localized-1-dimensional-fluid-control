module
public import Planar.WallData.Continuity
public import SingleControl.AppendixWallBarrierSpatial
public import SingleControl.AppendixWallBarrierTime
public import SingleControl.AppendixWallBarrierEquation
public import Boundary.BarrierFlux
public import Boundary.WallLinear

/-! # The separated exponential comparison profile in the weak equation -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Real
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
  {φ ψ : Plane → ℝ} {x : Plane}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

open Planar.WallData (read read_ae)

theorem scaled_grad (hφ : ContDiff ℝ ∞ φ) (a : ℝ) :
    gradient (a • φ) = a • gradient φ := by
  funext y
  change gradMap (fderiv ℝ (a • φ) y) = a • gradMap (fderiv ℝ φ y)
  rw [((hφ.differentiable (by simp) y).hasFDerivAt.const_smul a).fderiv,map_smul]

theorem scaled_lap (hφ : Majorant α φ) (a : ℝ) (y : Plane) :
    divergence (gradient (a • φ)) y = a * (α^2 * φ y) := by
  rw [scaled_grad hφ.smooth,← hφ.lap]
  have he := ((smooth_gradient hφ.smooth).differentiable (by simp) y).hasFDerivAt.const_smul a
  simp [divergence,he.fderiv,mul_add]

private theorem scaled_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dom : Domain Ω Γ) {g : Plane → E} (hg : Continuous g) (a : ℝ) :
    ∀ᵐ y ∂volume.restrict Ω, (a • read dom hg : Lp E 2 (volume.restrict Ω)) y = a • g y := by
  filter_upwards [read_ae dom hg,Lp.coeFn_smul a (read dom hg)] with y hy he
  rw [he,Pi.smul_apply,hy]

variable {a b g : ℝ → ℝ}

theorem Growth.data (ha : Growth S M g a b) (dom : Domain Ω Γ) (hφ : Majorant α φ) :
    ∃ (Q : ℝ → Scalar Ω) (G : ℝ → H Ω) (L A : ℝ → Scalar Ω),
      ContinuousOn Q (Icc 0 S) ∧ ContinuousOn G (Icc 0 S) ∧
      ContinuousOn L (Icc 0 S) ∧ MemLp A 2 τ ∧
      (∀ t, ∀ᵐ y ∂volume.restrict Ω, Q t y = a t * φ y ∧ G t y = a t • gradient φ y ∧
        L t y = a t * (α^2 * φ y) ∧ A t y = b t * φ y) ∧
      (∀ t ∈ Icc 0 S, Q t - Q 0 = ∫ s in (0:ℝ)..t, A s) := by
  let H := hφ.smooth.continuous
  let G := (smooth_gradient hφ.smooth).continuous
  let L : Continuous (fun y => α^2 * φ y) := continuous_const.mul H
  refine ⟨fun t => a t • read dom H,fun t => a t • read dom G,fun t => a t • read dom L,
    fun t => b t • read dom H,ha.cont.smul continuousOn_const,ha.cont.smul continuousOn_const,
    ha.cont.smul continuousOn_const,(ContinuousLinearMap.toSpanSingleton ℝ (read dom H)).comp_memLp' ha.finite,fun t => ?_,fun t ht => ?_⟩
  · filter_upwards [scaled_ae dom H (a t),scaled_ae dom G (a t),scaled_ae dom L (a t),
      scaled_ae dom H (b t)] with y h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  rw [← sub_smul,intervalIntegral.integral_smul_const,ha.primitive t ht]

theorem Majorant.graph {Q : Scalar Ω} {G : H Ω} (hφ : Majorant α φ) {r : ℝ}
    (h : ∀ᵐ y ∂volume.restrict Ω, Q y = r * φ y ∧ G y = r • gradient φ y) :
    LiftGraph Q G (r • φ) := by
  refine ⟨hφ.smooth.const_smul r,0,0,⟨fun _ => 0,tendsto_const_nhds,by simp⟩,?_,?_⟩
  · filter_upwards [h,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y hy he
    rw [hy.1,he,Pi.zero_apply,zero_add]
    rfl
  filter_upwards [h,Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with y hy he
  rw [hy.2,he,Pi.zero_apply,zero_add,scaled_grad hφ.smooth]
  rfl

end SingleControl.AppendixWall
