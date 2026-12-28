module
public import SingleControl.DriftCompareTruncation

/-! # The drift product is square integrable without a boundary restriction -/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Wall.Kinetic Planar.FreeControl
variable {w : ℝ → Scalar Ω} {W B : ℝ → H Ω}

private theorem first_product (dom : Domain Ω Γ)
    {U : ℝ → H1 Ω} (hU : MemLp U ⊤ τ)
    (hw : ContinuousOn w (Icc 0 T)) (hW : MemLp W 2 τ)
    (hg : ∀ᵐ t ∂τ, Interior (w t) (W t)) :
    ∃ B : ℝ → H Ω, MemLp B 2 τ ∧ ∀ᵐ t ∂τ, Product (w t) ((U t).val 0) (B t) := by
  obtain ⟨C,hC⟩ := scalar_lady dom
  have hz := continuous_mem hw
  have hd := (value Ω).comp_memLp' hU
  have hp : ∀ᵐ t ∂τ, ∃ p, Product (w t) ((U t).val 0) p := by
    filter_upwards [hg] with t ht
    exact product_exists (hC.estimate _ _ ht).mem (hC.velocity (U t)).mem
  obtain ⟨P,hP,he⟩ := measurable_product hd.aestronglyMeasurable hz.aestronglyMeasurable hp
  have hi : MemLp (fun t => ‖(U t).val 0‖ * ‖U t‖) 2 τ :=
    hd.norm.mul (hU.mono_exponent (show 2 ≤ ⊤ from le_top)).norm
  have hj : IntegrableOn (fun t => (‖(U t).val 0‖ * ‖U t‖) * (‖w t‖ + ‖W t‖)) (Icc 0 T) :=
    hi.integrable_mul (hz.norm.add hW.norm)
  have hc : ContinuousOn (fun t => (C * ‖w t‖) * (4*C)) (Icc 0 T) :=
    (continuousOn_const.mul hw.norm).mul continuousOn_const
  refine ⟨P,(memLp_two_iff_integrable_sq_norm hP).mpr ?_,he⟩
  refine (hj.mul_continuousOn hc isCompact_Icc).mono' (hP.norm.pow 2) ?_
  filter_upwards [he,hg] with t ht ht'
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (ht.bound (hC.estimate _ _ ht') (hC.velocity (U t))).trans_eq ?_
  ring

theorem Regular.product (dom : Domain Ω Γ) (h : Regular T D) (hw : ContinuousOn w (Icc 0 T))
    (hW : MemLp W 2 τ) (hg : ∀ᵐ t ∂τ, Interior (w t) (W t)) :
    ∃ B : ℝ → H Ω, MemLp B 2 τ ∧ ∀ᵐ t ∂τ, Product (w t) (D t) (B t) := by
  rcases h with ⟨U,hU,hd⟩ | ⟨U,hU,hd⟩
  · obtain ⟨B,hB,he⟩ := first_product dom hU hw hW hg
    refine ⟨B,hB,?_⟩
    filter_upwards [he,hd] with t ht he'
    rwa [← he']
  · refine ⟨_,drift_memLp ((bounded Ω).comp_memLp' hU) hw,?_⟩
    filter_upwards [hd] with t ht using bounded_product ht _

theorem Regular.product_mem (dom : Domain Ω Γ) (h : Regular T D) (hw : ContinuousOn w (Icc 0 T))
    (hW : MemLp W 2 τ) (hg : ∀ᵐ t ∂τ, Interior (w t) (W t))
    (hb : ∀ᵐ t ∂τ, Product (w t) (D t) (B t)) : MemLp B 2 τ := by
  obtain ⟨P,hP,he⟩ := h.product dom hw hW hg
  refine hP.ae_eq ?_
  filter_upwards [he,hb] with t ht ht' using Lp.ext (ht.trans ht'.symm)

end SingleControl.DriftCompare
