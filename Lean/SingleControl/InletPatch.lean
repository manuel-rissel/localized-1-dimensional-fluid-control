module
public import SingleControl.IdealUpdate
public import SingleControl.Moment
public import Planar.WallData.Normal

/-! # An outward cut on a patch inside any prescribed part of the inlet -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter Planar.ArcControl
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ U : Set Plane} {c : Arcs Ω Γ} {X : Plane → Plane}

theorem outward_patch (p : Densities c) (dom : Domain Ω Γ) (hX : Continuous X)
    (hu : IsOpen U) {y : ℝ} (hy : y ∈ Ioo 0 c.L) (hy' : c.ξ y ∈ U)
    (hn : ⟪vector (X (c.ξ y)),c.n y⟫_ℝ = p.u y) :
    ∃ E : Set Plane, IsOpen E ∧ closure E ⊆ U ∧ (frontier Ω ∩ E).Nonempty ∧
      ∀ x ∈ frontier Ω ∩ closure E, Outward Ω X x := by
  have hi : y ∈ Icc 0 c.L ∪ Icc c.d c.e := Or.inl (Ioo_subset_Icc_self hy)
  have hw : c.ξ y ∈ frontier Ω := by
    obtain ⟨V,_,h⟩ := dom.arc
    have hh : Γ ⊆ frontier Ω := h.subset.trans inter_subset_right
    exact hh (c.wall hi)
  obtain ⟨ρ,hs,_,_,he,hg⟩ := c.normal y hi
  have hp : 0 < fderiv ℝ ρ (c.ξ y) (X (c.ξ y)) := by
    rw [hg,real_inner_smul_right,Planar.WallData.gradient_pair] at hn
    exact pos_of_mul_pos_right (hn.symm ▸ p.in_pos y hy) (inv_nonneg.mpr (norm_nonneg _))
  have hc := (hs.continuous_fderiv (by simp)).clm_apply hX
  obtain ⟨V,hV,ho,hξ⟩ := mem_nhds_iff.mp he
  let D := U ∩ V ∩ {x | 0 < fderiv ℝ ρ x (X x)}
  have hd : IsOpen D := (hu.inter ho).inter (isOpen_lt continuous_const hc)
  obtain ⟨E,hE,h₁,h₂⟩ := normal_exists_closure_subset isClosed_singleton hd
    (singleton_subset_iff.mpr (show c.ξ y ∈ D from ⟨⟨hy',hξ⟩,hp⟩))
  refine ⟨E,hE,fun x hx => (h₂ hx).1.1,⟨_,hw,h₁ (mem_singleton _)⟩,?_⟩
  rintro x ⟨hx,he⟩
  have hv : ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0 :=
    (ho.eventually_mem (h₂ he).1.2).mono (fun _ hz => hV hz)
  exact ⟨ρ,hs.of_le (by simp),Spatial.Chart.defining_zero hs.continuous hx hv,
    hv.mono (fun _ h => h.mp),(h₂ he).2⟩

end SingleControl.Cut
