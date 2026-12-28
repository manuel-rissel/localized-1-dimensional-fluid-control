module
public import SingleControl.WordArea
import Mathlib.Tactic.Positivity

/-! # Strong approximation after a fixed terminal cut -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Bracket SingleControl.Chart SingleControl.Hamilton
open scoped Topology

variable {Ω Γ E U : Set Plane} {X : Plane → Plane} {A L : ℝ}
    (g : Switched.Generator X A) {v f : Plane → Plane}

abbrev Word (Ω E U : Set Plane) (L : ℝ) (v : Plane → Plane) :=
  Moves (sources Ω E) U (initial g (closure Ω) L) v

theorem accepted (hl : 0 ≤ L) {x : Plane} (hx : x ∈ finalSet g Ω L) :
    g.Φ (-L) x ∈ initial g (closure Ω) L ∩ Ω :=
  ⟨fun t ht => subset_closure (backward g hx t ht),hx L ⟨hl,le_rfl⟩⟩

def cutWord (dom : Domain Ω Γ) (hu : IsOpen U) (hd : Disjoint U (frontier Ω ∩ E))
    (hl : 0 ≤ L) (hw : Word g Ω E U L v) : Passage Ω where
  active := finalSet g Ω L
  back := v ∘ g.Φ (-L)
  meas := meas g dom.isOpen _
  area := (word_area hw).comp (g.area _)
  stays := fun _ hx => word_inside dom hu hd hw (accepted g hl hx)

theorem word_limit (dom : Domain Ω Γ) (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty)
    (hu : IsOpen U) (hi : Ω ⊆ U) (hd : Disjoint U (frontier Ω ∩ E))
    (hf : Allowed Ω f) (hl : 0 ≤ L) (hs : initial g (closure Ω) L ⊆ U)
    {C : Set (Vorticity Ω)} (hc : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∃ v, ∃ hw : Word g Ω E U L v, ∀ u ∈ C,
      ‖(cutWord g dom hu hd hl hw).operator dom.isOpen u -
        (after g dom hf L hl).operator dom.isOpen u‖ < ε := by
  let δ := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h (n : ℕ) := rearrange dom ho ha hu hi hd hf (compact g dom.bounded hl)
    (subset_inter (initial_sub g hl) hs) (show 0 < δ n by unfold δ; positivity)
  choose v hv hv' using h
  let p := fun n => cutWord g dom hu hd hl (hv n)
  suffices hlim : ∀ᶠ n in atTop, ∀ u ∈ C, ‖(p n).operator dom.isOpen u -
      (after g dom hf L hl).operator dom.isOpen u‖ < ε by
    obtain ⟨n,hn⟩ := hlim.exists
    exact ⟨v n,hv n,hn⟩
  apply Passage.uniform dom _ hc he
  refine Eventually.of_forall fun x => ⟨Eventually.of_forall fun _ => Iff.rfl,fun hx => ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hv' n _ (accepted g hl hx).1).le) hδ)

end SingleControl.Cut
