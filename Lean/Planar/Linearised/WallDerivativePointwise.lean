module

public import Planar.Linearised.WallBoundsSmooth
public import Planar.Linearised.WallDerivativeField

/-! # Advection and inverse curl on the closed fluid region

A continuous representative for an H² state determines all its values
on the closure. This identifies the transport term on a smooth scalar
field. The componentwise elliptic estimate also gives a smooth velocity
for every time-dependent scalar with smooth lifts in all spatial norms.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped ContDiff

variable {Ω Γ : Set Plane} {S : ℝ}
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 600000

namespace Sobolev
variable (dom : Domain Ω Γ)

theorem values_eq {v : State dom 2} {f : Plane → ℝ} (hc : Continuous f)
    (he : ⇑(scalar dom 2 v) =ᵐ[μΩ] f) : values dom v = WallData.restrictTo dom hc := by
  apply sample_injective dom
  exact ((values_exists dom).choose_spec v).trans
    (Lp.ext (he.trans (WallData.read_ae dom hc).symm))

theorem velocity_curve (w : ℝ → Scalar Ω)
    (hw : ∀ m, ∃ v : ℝ → State dom m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar dom m (v t) = w t) :
    ∃ U : ℝ → Plane → Plane,
      (∀ t ∈ Icc 0 S, ∀ᵐ x ∂μΩ, curlVelocity dom (w t) x =
        WithLp.toLp 2 ![(U t x).1,(U t x).2]) ∧
      ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 S ×ˢ closure Ω) ∧
      ∀ t, ContDiff ℝ ∞ (U t) := by
  let c := fun i t => component Ω i (curlVelocity dom (w t))
  have h (i : Fin 2) (m : ℕ) :
      ∃ v : ℝ → State dom m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
        ∀ t ∈ Icc 0 S, scalar dom m (v t) = c i t := by
    obtain ⟨L,hL⟩ := biot dom m i
    obtain ⟨v,hv,he⟩ := hw m
    exact ⟨L ∘ v,L.contDiff.comp_contDiffOn hv,fun t ht =>
      (hL (v t)).trans (by rw [he t ht])⟩
  obtain ⟨a,ha,ea⟩ := smooth_curve dom (c 0) (h 0)
  obtain ⟨b,hb,eb⟩ := smooth_curve dom (c 1) (h 1)
  refine ⟨fun t x => ((a t).val x,(b t).val x),?_,ha.joint.prodMk hb.joint,
    fun t => (smooth (a t)).prodMk (smooth (b t))⟩
  intro t ht
  filter_upwards [component_ae Ω 0 (curlVelocity dom (w t)),
    component_ae Ω 1 (curlVelocity dom (w t)),ea t ht,eb t ht] with x h₀ h₁ e₀ e₁
  ext i
  fin_cases i
  · exact h₀.symm.trans e₀
  · exact h₁.symm.trans e₁

end Sobolev

namespace Operators
variable {dom : Domain Ω Γ} {V : ℝ → Plane → Plane}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))

include hv in
theorem advection_continuous (t : Time S) (u : Smooth) :
    Continuous (fun x => fderiv ℝ u.val x (V t x)) :=
  ((Sobolev.smooth u).continuous_fderiv (by simp)).clm_apply
    (hv.continuous.comp (continuous_const.prodMk continuous_id))

theorem advection_pointwise (t : Time S) (u : Smooth) :
    values dom (A.advection hv 2 t (ofSmooth dom 3 u)) =
      WallData.restrictTo dom (advection_continuous hv t u) :=
  values_eq dom (advection_continuous hv t u) (A.advection_smooth hv 2 t u)

end Operators
end Planar.Linearised.Wall
