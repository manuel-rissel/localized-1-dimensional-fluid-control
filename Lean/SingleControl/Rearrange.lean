module
public import SingleControl.SignedFlows
public import SingleControl.VanishingCut

/-! # Approximation of all interior rearrangements by harmonic motions -/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial Set

variable {C U : Set Plane} {f : Plane → Plane} {A : Fields}

theorem Moves.continuous (h : Moves A U C f) : Continuous f := by
  induction h with
  | stay => exact continuous_id
  | flow g _ _ _ => exact g.joint.continuous.comp (continuous_const.prodMk continuous_id)
  | comp _ _ hf hg => exact hg.comp hf

theorem Moves.endpoints (h : Moves A U C f) : MapsTo f C U := by
  induction h with
  | stay h => exact fun _ hx => h hx
  | flow g _ t hs => exact fun x hx => hs x hx t le_rfl
  | comp _ _ _ hg => exact fun _ hx => hg (mem_image_of_mem _ hx)

end SingleControl.Bracket

namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket Set
open scoped Topology ContDiff

variable {Ω Γ E C U : Set Plane} {f : Plane → Plane} {ε : ℝ}

/-- All starting points use one sequence. Every intermediate segment
stays in U. The fields come from globally smooth streams harmonic on
the fluid, with trace zero off the chosen wall patch. -/
theorem rearrange (dom : Domain Ω Γ) (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty)
    (hu : IsOpen U) (hi : Ω ⊆ U) (hd : Disjoint U (frontier Ω ∩ E))
    (h : Hamilton.Allowed Ω f) (hc : IsCompact C) (hC : C ⊆ closure Ω ∩ U) (he : 0 < ε) :
    ∃ v, Moves (sources Ω E) U C v ∧ ∀ x ∈ C, dist (v x) (f x) < ε := by
  induction h generalizing C ε with
  | identity => exact ⟨id,.stay (hC.trans inter_subset_right),fun _ _ => by simpa using he⟩
  | flow hp _ hs g t => exact signed_time g dom ho ha hu hi hd hp hs hc hC t he
  | @comp f g hf hg ih ik =>
    have huc := dom.bounded.isCompact_closure.uniformContinuousOn_of_continuous
      hf.continuous.continuousOn
    obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) (half_pos he)
    obtain ⟨v,hv,h₁⟩ := ik hc hC hδ
    have hm := preserve dom hu hd hv (hC.trans inter_subset_left)
    have hD : v '' C ⊆ closure Ω ∩ U := image_subset_iff.mpr
      (fun x hx => ⟨hm hx,hv.endpoints hx⟩)
    obtain ⟨w,hw,h₂⟩ := ih (hc.image hv.continuous) hD (half_pos he)
    refine ⟨w ∘ v,.comp hv hw,fun x hx => ?_⟩
    have hx' := (hg.inside dom).closure hg.continuous (hC hx).1
    have hf' := hmod (v x) (hm hx) (g x) hx' (h₁ x hx)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add
      (h₂ _ (mem_image_of_mem v hx)) hf').trans_eq (add_halves ε))

end SingleControl.Chart
