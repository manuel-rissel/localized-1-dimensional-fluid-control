module
public import SingleControl.AppendixEstimatesCompare

/-! One-sided barrier comparison for rough traces. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Wall.Kinetic SingleControl.DriftCompare SingleControl.AppendixWall
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {φ : Plane → ℝ} {x : Plane}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
variable {a b : ℝ → ℝ}

private theorem residual_sign (hφ : Majorant α φ) {u : Vec} {r r' d : ℝ}
    (hr : 0 ≤ r) (hr' : r' = r * (κ * α^2 + α * d)) (hu : ‖u‖ ≤ d) (y : Plane) :
    0 ≤ r' * φ y + ⟪r • gradient φ y,u⟫_ℝ - κ * (r * (α^2 * φ y)) := by
  have h := mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans ((abs_real_inner_le_norm (gradient φ y) u).trans
    (mul_le_mul (hφ.grad y) hu (norm_nonneg _) ((norm_nonneg _).trans (hφ.grad y))))) hr
  rw [hr',real_inner_smul_left]
  linarith only [h]

theorem upper (ha : Growth S M (growthRate κ α D) a b) (hφ : Majorant α φ)
    (p : Path κ S D z W) (dom : Domain Ω Γ) (hk : 0 ≤ κ) (hS : 0 ≤ S)
    (hM : 0 ≤ M) (hz : z 0 = 0)
    {g : Plane → ℝ} (hf : ∀ᵐ t ∂τ, TraceLE (z t) g)
    (hb : ∀ t ∈ Icc 0 S, ∀ y ∈ frontier Ω, g y ≤ a t * φ y) :
    ∀ᵐ y ∂volume.restrict Ω, z S y ≤ a S * φ y := by
  obtain ⟨Q,G,L,A,hQ,hG,hL,hA,hdata,he⟩ := ha.data dom hφ
  have h₁ (t : ℝ) : ContDiff ℝ ∞ (a t • φ) := hφ.smooth.const_smul (a t)
  have hw (t : ℝ) (_ : t ∈ Icc 0 S) : ∀ᵐ y ∂volume.restrict Ω,
      Q t y = (a t • φ) y ∧ G t y = gradient (a t • φ) y ∧
      L t y = divergence (gradient (a t • φ)) y := by
    filter_upwards [hdata t] with y hy
    rw [scaled_lap hφ,scaled_grad hφ.smooth]
    exact ⟨hy.1,hy.2.1,hy.2.2.1⟩
  obtain ⟨R,hR,hweak,hres⟩ := smooth_equation (κ := κ) dom h₁ p.bound p.drift hQ hG hL hA hw he
  have hgm : MemLp G 2 τ :=
    (memLp_two_iff_integrable_sq_norm (hG.aestronglyMeasurable measurableSet_Icc)).mpr
      (hG.norm.pow 2).integrableOn_Icc
  have hb : ∀ᵐ y ∂volume.restrict Ω, z S y ≤ Q S y := by
    refine p.barrier dom hk hS hQ hgm hR ?_ hweak ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact smooth (h₁ t) ((hw t ht).mono fun _ h => ⟨h.1,h.2.1⟩)
    · rw [hz]
      filter_upwards [hdata 0,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y hy he
      rw [he,Pi.zero_apply,hy.1]
      exact mul_nonneg (hM.trans (ha.lower 0 (left_mem_Icc.mpr hS))) (hφ.nonneg y)
    · filter_upwards [hf,ae_restrict_mem measurableSet_Icc] with t ht ht'
      exact ht _ _ _ (hφ.graph ((hdata t).mono fun _ h => ⟨h.1,h.2.1⟩)) (hb t ht')
    filter_upwards [hres,p.drift,ae_restrict_mem measurableSet_Icc] with t ht hd ht'
    obtain ⟨U,hU,_⟩ := hd
    filter_upwards [ht U hU,multiplier_norm _ _ hU,hdata t] with y hy hu hw'
    intro _
    rw [hy,hw'.2.2.2,hw'.2.1,hw'.2.2.1]
    exact residual_sign hφ (hM.trans (ha.lower t ht')) (ha.rate t) hu _
  filter_upwards [hb,hdata S] with y hy hh using hy.trans_eq hh.1

end SingleControl.AppendixEstimates.Passage
