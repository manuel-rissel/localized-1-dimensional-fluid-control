module
public import SingleControl.CutWord

/-! # An outward patch is excluded by every positive cut -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Bracket SingleControl.Chart SingleControl.Hamilton
open scoped Topology ContDiff

variable {Ω Γ E U : Set Plane} {X : Plane → Plane} {A L : ℝ}
    (g : Switched.Generator X A) {v f : Plane → Plane}

def Outward (Ω : Set Plane) (X : Plane → Plane) (z : Plane) :=
  ∃ ρ : Plane → ℝ, ContDiff ℝ 1 ρ ∧ ρ z = 0 ∧
    (∀ᶠ x in 𝓝 z, x ∈ Ω → ρ x < 0) ∧ 0 < fderiv ℝ ρ z (X z)

theorem leaves {x : Plane} (hl : 0 < L) (hx : Outward Ω X x) :
    x ∉ initial g (closure Ω) L := by
  obtain ⟨ρ,hr,hz,hn,hp⟩ := hx
  obtain ⟨V,hV,hv,hx⟩ := mem_nhds_iff.mp hn
  have hs : ∀ y ∈ V ∩ closure Ω, ρ y ≤ 0 := by
    intro y hy
    by_contra! h
    obtain ⟨z,⟨hz,hz'⟩,hΩ⟩ := mem_closure_iff.mp hy.2
      (V ∩ {z | 0 < ρ z}) (hv.inter (isOpen_lt continuous_const hr.continuous)) ⟨hy.1,h⟩
    exact (hV hz hΩ).not_ge (le_of_lt hz')
  have hd := (hr.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (g.curve x 0)
  rw [g.identity] at hd
  intro hi
  apply hp.not_ge
  apply le_of_tendsto hd.tendsto_slope_zero_right
  have hv' : ∀ᶠ t : ℝ in 𝓝 0, g.Φ t x ∈ V :=
    (g.curve x 0).continuousAt.eventually (hv.eventually_mem (by simpa only [g.identity] using hx))
  filter_upwards [Ioc_mem_nhdsGT hl,hv'.filter_mono nhdsWithin_le_nhds] with t ht ht'
  simp only [Function.comp_apply, zero_add, g.identity, hz, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (hs _ ⟨ht',hi t ⟨ht.1.le,ht.2⟩⟩)

theorem clearance (hl : 0 < L) (he : ∀ x ∈ frontier Ω ∩ closure E, Outward Ω X x) :
    initial g (closure Ω) L ⊆ (frontier Ω ∩ closure E)ᶜ :=
  fun x hx h => leaves g hl (he x h) hx

end SingleControl.Cut
