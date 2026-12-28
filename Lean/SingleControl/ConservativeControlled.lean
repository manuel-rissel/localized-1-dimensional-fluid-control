module
public import SingleControl.ConservativeMomentum

/-! # Pressure in the controlled vorticity formulation -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
local notation "μ" => volume.restrict Ω

open Planar.WallData

theorem prescribed_divergence (dom : Domain Ω Γ) {N : Plane → ℝ} {u : H1 Ω}
    (h : Prescribed dom N u) :
    ∀ᵐ x ∂μ, u.val 1 x 0 + u.val 2 x 1 = 0 := by
  obtain ⟨ψ,hψ,_,hs⟩ := h
  let v := jet dom hψ
  have hv : ∀ᵐ x ∂μ, v.val 1 x 0 + v.val 2 x 1 = 0 := by
    filter_upwards [jet_partial dom hψ 0,jet_partial dom hψ 1] with x hx hy
    change v.val 1 x = _ at hx
    change v.val 2 x = _ at hy
    have h : divergence (stream ψ) x = 0 := divergence_turn_gradient hψ x
    rw [divergence,Fin.sum_univ_two,stream_deriv hψ,stream_deriv hψ] at h
    rw [hx,hy]
    exact h
  have hw : ∀ᵐ x ∂μ, (u-v).val 1 x 0 + (u-v).val 2 x 1 = 0 := by
    refine Filter.EventuallyEq.trans
      (f := fun x => (u-v).val 1 x 0 + (u-v).val 2 x 1)
      (laplacian_ae dom.isOpen (u-v) 0 ?_) (Lp.coeFn_zero ℝ 2 μ)
    intro q hq hk _
    have h₀ : (∫ x in Ω, q x * (0 : Scalar Ω) x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx,Pi.zero_apply,mul_zero]
    rw [h₀,neg_zero]
    exact hs q hq hk
  filter_upwards [hv,hw,Lp.coeFn_sub (u.val 1) (v.val 1),
    Lp.coeFn_sub (u.val 2) (v.val 2)] with x hx hy he hf
  simp only [Submodule.coe_sub,PiLp.sub_apply,he,hf,Pi.sub_apply] at hy
  linarith only [hx,hy]

theorem controlled_momentum (dom : Domain Ω Γ) {ν T : ℝ} {F : ℝ → H Ω} {N φ : ℝ → Plane → ℝ}
    {z₀ : Scalar Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω} {u : ℝ → H1 Ω}
    (r : Solution dom ν T F N φ z₀ z G u) :
    ∃ p, MomentumWithPressure ν T (fun t => (u t).val 0) G F p := by
  obtain ⟨B,hB,p,hp⟩ := controlled_pressure dom r
  exact ⟨p,conservative dom hp (fun _ _ => rfl)
    (fun t ht => r.curl t (Ioo_subset_Icc_self ht))
    (fun t ht => prescribed_divergence dom (r.normal t (Ioo_subset_Icc_self ht))) hB⟩

end SingleControl.Pressure

