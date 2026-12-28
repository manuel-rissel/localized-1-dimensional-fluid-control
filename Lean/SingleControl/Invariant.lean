module
public import SingleControl.Conserved

/-! # A common safe word preserves the closed region -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket
open Set Filter
open scoped Topology ContDiff

variable {Ω Γ U E K C : Set Plane} {ψ : Plane → ℝ}
    (g : Extension.Flow K ψ) {x : Plane} {t : ℝ}

/-- If the endpoint were outside, it would be outside for a whole open
set of starting points. The first integral would then vanish identically
on its intersection with the fluid, making the initial point stationary. -/
theorem invariant (dom : Domain Ω Γ) (hg : g.Z ∈ sources Ω E)
    (ho : IsOpen U) (he : Disjoint U (frontier Ω ∩ E)) (hx : x ∈ closure Ω)
    (hs : ∀ b : ℝ, |b| ≤ |t| → g.Φ b x ∈ U) : g.Φ t x ∈ closure Ω := by
  by_contra hn
  obtain ⟨s,harm,hw,ha⟩ := hg
  have hi : Icc (-|t|) |t| ×ˢ {x} ⊆ (joint g) ⁻¹' U := by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    change y = x at hy
    exact hy.symm ▸ hs r (abs_le.mpr hr)
  obtain ⟨V,W,_,hW,hv,hw',hs'⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (ho.preimage g.joint.continuous) hi
  let D := W ∩ (g.Φ t ⁻¹' (closure Ω)ᶜ)
  have hd : IsOpen D := hW.inter (isClosed_closure.isOpen_compl.preimage
    (g.joint.continuous.comp (continuous_const.prodMk continuous_id)))
  have hxd : x ∈ D := ⟨hw' (mem_singleton _),hn⟩
  have hz : EqOn s.ψ (fun _ => 0) (D ∩ Ω) := by
    intro y hy
    by_contra h
    exact hy.1.2 (stay_nonzero g s dom ha (fun z h₁ h₂ => hw z h₁ (fun hx => disjoint_left.mp he h₂ ⟨h₁,hx⟩))
      hy.2 h fun r hr => @hs' (r,y) ⟨hv (abs_le.mp hr),hy.1.1⟩)
  have hZ : EqOn g.Z (fun _ => 0) (D ∩ Ω) := by
    intro y hy
    have h₀ : s.ψ =ᶠ[𝓝 y] (fun _ => (0:ℝ)) :=
      ((hd.inter dom.isOpen).eventually_mem hy).mono fun _ h => hz h
    rw [ha (subset_closure hy.2)]
    simp [Extension.field,h₀.fderiv_eq]
  have hxc : x ∈ closure (D ∩ Ω) := by
    rw [mem_closure_iff]
    intro O hO hxo
    obtain ⟨z,hz',hΩ⟩ := mem_closure_iff.mp hx (O ∩ D) (hO.inter hd) ⟨hxo,hxd⟩
    exact ⟨z,hz'.1,hz'.2,hΩ⟩
  have hzero := hZ.closure g.smooth.continuous continuous_const hxc
  let w : Extension.Flow (closure Ω) s.ψ :=
    { g with agree := fun _ hz => ha hz }
  have hstay : g.Φ t x = x := Hamilton.stationary w hzero t
  exact hn (hstay.symm ▸ hx)

theorem preserve (dom : Domain Ω Γ) (ho : IsOpen U) (he : Disjoint U (frontier Ω ∩ E))
    {f : Plane → Plane} (hm : Moves (sources Ω E) U C f) (hi : C ⊆ closure Ω) :
    MapsTo f C (closure Ω) := by
  induction hm with
  | stay => exact fun _ hx => hi hx
  | flow g hg _ hs => exact fun x hx => invariant g dom hg ho he (hi hx) (hs x hx)
  | comp _ _ hf hl =>
    have h := hl (image_subset_iff.mpr (hf hi))
    exact fun x hx => h (mem_image_of_mem _ hx)

end SingleControl.Chart
