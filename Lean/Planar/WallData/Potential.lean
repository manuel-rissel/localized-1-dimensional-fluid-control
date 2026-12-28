module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallData.Primitive

/-! # The mean-zero gradient potential in (3.1) -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {ψ : Plane → ℝ}
local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

open FlowAnalysis.PhysicalStress (clm_apply_coordinates)

/-- Rotate a differential through a positive quarter turn. -/
def rotation : (Plane →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.apply ℝ ℝ e₁).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.apply ℝ ℝ e₂).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

def form (ψ : Plane → ℝ) (x : Plane) := rotation (fderiv ℝ ψ x)

theorem form_gradient (ψ : Plane → ℝ) (x : Plane) :
    gradMap (form ψ x) = stream ψ x := by
  ext i
  fin_cases i <;> simp [form,rotation,stream]

theorem closed_form (h : ContDiff ℝ ∞ ψ) (hl : ∀ x ∈ Ω, planarLap ψ x = 0)
    (x : Plane) (hx : x ∈ Ω) (u v : Plane) :
    fderiv ℝ (form ψ) x u v = fderiv ℝ (form ψ) x v u := by
  have he : fderiv ℝ (form ψ) x = rotation.comp (fderiv ℝ (fderiv ℝ ψ) x) :=
    (rotation.hasFDerivAt.comp x
      (((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)).fderiv
  have hh := hl x hx
  unfold planarLap at hh
  rw [he]
  simp only [ContinuousLinearMap.comp_apply,clm_apply_coordinates (fderiv ℝ (fderiv ℝ ψ) x) u,
    clm_apply_coordinates (fderiv ℝ (fderiv ℝ ψ) x) v]
  simp [rotation]
  linear_combination (u.1*v.2-u.2*v.1)*hh

/-- The potential is normalized by its actual integral in the fluid.
Its derivative is prescribed throughout the closure, including the wall. -/
theorem gradient_potential (dom : Domain Ω Γ) (h : ContDiff ℝ ∞ ψ)
    (hl : ∀ x ∈ Ω, planarLap ψ x = 0) :
    ∃ H : Plane → ℝ, ContDiff ℝ 1 H ∧ (∫ x in Ω, H x) = 0 ∧
      ∀ x ∈ closure Ω, gradient H x = stream ψ x := by
  have hc : ContDiff ℝ 1 (form ψ) :=
    rotation.contDiff.comp (h.fderiv_right (by simp))
  obtain ⟨p,hp,hD⟩ := primitive dom hc (closed_form h hl)
  let c := (∫ x in Ω, p x) / volume.real Ω
  have hm : volume.real Ω ≠ 0 := by
    exact ENNReal.toReal_ne_zero.mpr
      ⟨(dom.isOpen.measure_pos volume dom.nonempty).ne',
       ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne⟩
  refine ⟨fun x => p x - c,hp.sub contDiff_const,?_,?_⟩
  · let := finite dom
    have hi := (hp.continuous.continuousOn.integrableOn_compact dom.bounded.isCompact_closure
      (μ := volume)).mono_set subset_closure
    rw [integral_sub hi (integrable_const _),setIntegral_const,smul_eq_mul,
      show volume.real Ω * c = ∫ x in Ω, p x from mul_div_cancel₀ _ hm,sub_self]
  · intro x hx
    change gradMap (fderiv ℝ (fun y => p y - c) x) = _
    rw [((hD x hx).sub_const c).fderiv,form_gradient]

end Planar.WallData
