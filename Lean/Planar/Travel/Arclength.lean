module

public import Planar.Travel.Normal

/-! # Arclength and the normal on both physical arcs -/

@[expose] public noncomputable section
namespace Planar.Travel
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ArcControl InletProof
variable {c : Arcs Ω Γ} {p : Densities c} {q φ : ℝ → ℝ} {a b t y S : ℝ}
  {dom : Domain Ω Γ} {d : Chart Ω (frontier Ω)}

theorem aligned_deriv (hd : c.Aligned d) (hy : y ∈ Ioo (0:ℝ) 5) {l : ℝ → ℝ}
    (hl : HasDerivAt l a y) (ha : 0 < a) (hm : l y ∈ ArcControl.region c)
    (he : d.ξ =ᶠ[𝓝 y] c.ξ ∘ l) : d.rate y = a ∧ d.n y = c.n (l y) := by
  have hw : l y ∈ Icc 0 c.L ∪ Icc c.d c.e := hm.imp (fun h => Ioo_subset_Icc_self h)
    (fun h => Ioo_subset_Icc_self h)
  have hu : ‖c.n (l y)‖ = 1 := by
    obtain ⟨ρ,_,_,hn,_,he'⟩ := c.normal _ hw
    rw [he',norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hn)]
  have hdv : deriv d.ξ y = a • deriv c.ξ (l y) :=
    (((c.smooth.differentiable (by simp) _).hasDerivAt.scomp y hl).congr_of_eventuallyEq he).deriv
  have h := hd.oriented y hy
  rw [hdv,Arc.vector_smul,c.oriented _ hw] at h
  have hr := congrArg norm h
  rw [norm_smul_of_nonneg ha.le,norm_smul_of_nonneg (d.rate_pos y).le,
    Arc.turn_norm,Arc.turn_norm,d.norm_normal hy,hu,mul_one,mul_one] at hr
  refine ⟨hr.symm,?_⟩
  rw [hr] at h
  have h' := smul_right_injective _ (d.rate_pos y).ne' h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← Arc.turn_norm,map_sub,h',sub_self,norm_zero]

theorem align_in (hd : c.Aligned d) (hy : y ∈ Ioo (1:ℝ) 2) :
    d.rate y = c.L ∧ d.n y = c.n (c.inletPos y) := by
  refine aligned_deriv hd ⟨by linarith [hy.1],by linarith [hy.2]⟩ (l := c.inletPos)
    ?_ c.pos (.inl (c.inlet_iff.mpr hy)) ?_
  · simpa only [mul_one] using! (((hasDerivAt_id' y).sub_const 1).const_mul c.L)
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hd.inlet _ (Ioo_subset_Icc_self hz)

theorem align_out (hd : c.Aligned d) (hy : y ∈ Ioo (3:ℝ) 4) :
    d.rate y = c.e-c.d ∧ d.n y = c.n (c.outletPos y) := by
  refine aligned_deriv hd ⟨by linarith [hy.1],by linarith [hy.2]⟩ (l := c.outletPos)
    ?_ (sub_pos.mpr c.length_pos) (.inr (c.outlet_iff.mpr hy)) ?_
  · simpa only [mul_one] using! ((((hasDerivAt_id' y).sub_const 3).const_mul
      (c.e-c.d)).const_add c.d)
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hd.outlet _ (Ioo_subset_Icc_self hz)

theorem inlet_label (hy : y ∈ Ioo 0 c.L) :
    ∃ z ∈ Ioo (1:ℝ) 2, c.inletPos z = y := by
  have he : c.inletPos (Wall.label c.L y) = y := Inlet.length_label c.pos y
  exact ⟨_,c.inlet_iff.mp (he.symm ▸ hy),he⟩

theorem outlet_label (hy : y ∈ Ioo c.d c.e) :
    ∃ z ∈ Ioo (3:ℝ) 4, c.outletPos z = y := by
  have he : c.outletPos (3+(y-c.d)/(c.e-c.d)) = y := by
    unfold Arcs.outletPos
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (sub_pos.mpr c.length_pos).ne',add_sub_cancel]
  exact ⟨_,c.outlet_iff.mp (he.symm ▸ hy),he⟩

end Planar.Travel
