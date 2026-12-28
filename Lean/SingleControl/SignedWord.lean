module
public import SingleControl.SignedSingle

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recursive comparison for all intermediate harmonic words -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


variable {w : Plane → Plane}

theorem continuous_moves {A : Fields} {U : Set Plane} (h : Moves A U C w) : Continuous w := by
  induction h with
  | stay => exact continuous_id
  | flow g _ _ _ => exact g.joint.continuous.comp (continuous_const.prodMk continuous_id)
  | comp _ _ hu hv => exact hv.comp hu

theorem word (hw : WeightedControl dom p Y p.u) (hl : LocalTraces dom c Y p.u)
    (hp : Patch dom p Y E) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (h : Moves (SingleControl.Chart.sources Ω E) (inlet c)ᶜ C w)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) :
    Links dom c Y p.u l (through dom (patch_disjoint hp) l hm h) := by
  induction h generalizing l with
  | stay => exact Links.refl _ _ _ _ _
  | flow g hg t hs => exact one hw hl hp g hg hc hi hs l hm
  | comp hf hg first last =>
    let u := through dom (patch_disjoint hp) l hm hf
    have hv := SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl
      (patch_disjoint hp) hf hi
    have h₁ := first hc hi l hm
    have h₂ := last (hc.image (continuous_moves hf)) (image_subset_iff.mpr hv)
      u (fun _ hx => mem_image_of_mem _ (hm hx))
    exact h₁.comp h₂

theorem words (hw : WeightedControl dom p Y p.u) (hl : LocalTraces dom c Y p.u)
    (hp : Patch dom p Y E) (m : Cut.OutwardLift p Y) :
    Words dom m p.u E (inlet c)ᶜ (inlet_closed c).isOpen_compl (patch_disjoint hp) := by
  intro L hL v hv
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hc := Cut.compact m.flow dom.bounded hL.le
  have hi := Cut.initial_sub m.flow (Ω := closure Ω) hL.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
    fun _ hx => (Cut.accepted m.flow hL.le hx).1
  exact word hw hl hp hc hi hv l hm

end SingleControl.Signed
