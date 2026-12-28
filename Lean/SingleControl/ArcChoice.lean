module

public import Planar.Arcs
import Boundary.Arc
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith

/-! # Choosing two arclength arcs inside any open control set -/

@[expose] public noncomputable section
namespace SingleControl.Wall
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open scoped Topology ContDiff

/-- A smooth change of variable stays in the chart even outside the two
arcs. It agrees locally with affine rescaling up to all four endpoints. -/
private theorem chart_parameter {L : ℝ} (hL : 0 < L) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ Ioo (0:ℝ) 5) ∧
      ∀ t ∈ Icc (0:ℝ) (3*L), f t = 1 + t/L ∧ HasDerivAt f L⁻¹ t := by
  have hsub : Icc (-L/2) (7*L/2) ⊆ Ioo (-L) (4*L) := by
    rintro t ⟨ht,ht'⟩
    constructor <;> linarith
  obtain ⟨χ, hχ, hr, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_Ioo isClosed_Icc hsub
  let f := fun t => 1 + χ t * t / L
  refine ⟨f, contDiff_const.add ((hχ.mul contDiff_id).div_const L), ?_, ?_⟩
  · intro t
    by_cases ht : χ t = 0
    · simp [f, ht]
    have hm : t ∈ Ioo (-L) (4*L) := hs ▸ (show t ∈ Function.support χ from ht)
    obtain ⟨ha, hb⟩ := hm
    have hu := (hr (mem_range_self t)).2
    have hp := lt_of_le_of_ne (hr (mem_range_self t)).1 (Ne.symm ht)
    have hl : -1 < χ t * t / L := (lt_div_iff₀ hL).mpr (by
      linarith [mul_lt_mul_of_pos_left ha hp, mul_le_mul_of_nonneg_right hu hL.le])
    have hh : χ t * t / L < 4 := (div_lt_iff₀ hL).mpr (by
      linarith [mul_lt_mul_of_pos_left hb hp, mul_le_mul_of_nonneg_right hu hL.le])
    change 0 < 1 + χ t * t / L ∧ 1 + χ t * t / L < 5
    constructor <;> linarith
  · rintro t ⟨ht, ht'⟩
    have hn : Ioo (-L/2) (7*L/2) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hf : f =ᶠ[𝓝 t] (fun s => 1 + s/L) := by
      filter_upwards [hn] with s h
      simp [f, (he s).mp (Ioo_subset_Icc_self h)]
    refine ⟨hf.eq_of_nhds, HasDerivAt.congr_of_eventuallyEq ?_ hf⟩
    simpa only [one_div] using (((hasDerivAt_id' t).div_const L).const_add 1)

/-- Every admissible control set contains two disjoint oriented closed
arcs with a common smooth extension of their arclength parametrizations. -/
theorem choose_arcs {Ω Γ : Set Plane} (dom : Domain Ω Γ) : Nonempty (Arcs Ω Γ) := by
  obtain ⟨c, _, ho⟩ := dom.oriented_chart
  have hL := c.L_pos
  obtain ⟨f,hf,hm,he⟩ := chart_parameter hL
  have hs : Icc (0:ℝ) c.L ∪ Icc (2*c.L) (3*c.L) ⊆ Icc (0:ℝ) (3*c.L) := by
    rintro t (⟨h,h'⟩ | ⟨h,h'⟩) <;> constructor <;> linarith
  refine ⟨⟨c.L, 2*c.L, 3*c.L, hL, by linarith, by linarith, c.ξ ∘ f, c.n ∘ f,
    c.smooth.comp_contDiff hf hm, c.normal_smooth.comp_contDiff hf hm,
    ?_, fun t _ => c.image (hm t), ?_, fun t _ => c.normal _ (hm t)⟩⟩
  · intro x hx y hy h
    have hxy := c.inj (hm x) (hm y) h
    rw [(he x (hs hx)).1, (he y (hs hy)).1] at hxy
    exact (div_left_inj' hL.ne').mp (add_left_cancel hxy)
  · intro t ht
    have hd := ((c.smooth.contDiffAt (isOpen_Ioo.mem_nhds (hm t))).differentiableAt
      (by simp)).hasDerivAt
    rw [(hd.scomp t (he t (hs ht)).2).deriv, Arc.vector_smul, ho _ (hm t),
      smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    rfl

end SingleControl.Wall
