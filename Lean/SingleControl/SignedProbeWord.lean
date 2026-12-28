module
public import SingleControl.SignedProbe

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arbitrary words of separately available probes before the negative passage -/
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


variable {w : Plane → Plane} {L : ℝ} {m : Cut.OutwardLift p Y}

theorem disjoint (c : Arcs Ω Γ) : Disjoint (inlet c)ᶜ (frontier Ω ∩ inlet c) :=
  disjoint_compl_left.mono_right inter_subset_right

theorem probe_word (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (h : Moves (probes dom p Y) (inlet c)ᶜ C w)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) :
    Links dom c Y p.u l (through dom (disjoint c) l hm (move_sub h probes_sub)) := by
  induction h generalizing l with
  | stay => exact Links.refl _ _ _ _ _
  | flow g hg t hs => exact single_probe hY g hg hc hi hs l hm
  | comp hf hg first last =>
    let u := through dom (disjoint c) l hm (move_sub hf probes_sub)
    have hv := SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl
      (disjoint c) (move_sub hf probes_sub) hi
    have h₁ := first hc hi l hm
    have h₂ := last (hc.image (continuous_moves hf)) (image_subset_iff.mpr hv)
      u (fun _ hx => mem_image_of_mem _ (hm hx))
    exact h₁.comp h₂

/-- Each intermediate probe only needs its own available trace. -/
theorem probe_kick (hY : ProfileLift p Y) (hcut : Cut.realizes m dom) (hL : 0 < L)
    (hw : Moves (probes dom p Y) (inlet c)ᶜ (Cut.initial m.flow (closure Ω) L) w) :
    Mesh.Kick dom c Y p.u ((Cut.cutWord m.flow dom (inlet_closed c).isOpen_compl
      (disjoint c) hL.le (move_sub hw probes_sub)).operator dom.isOpen) (-L) L := by
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hc := Cut.compact m.flow dom.bounded hL.le
  have hi := Cut.initial_sub m.flow (Ω := closure Ω) hL.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
    fun _ hx => (Cut.accepted m.flow hL.le hx).1
  intro a d T η ε
  exact (probe_word hY hc hi hw l hm).kick (last_kick hY hcut hL)

theorem probe_limit (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hm : MapsTo l.back l.active C) (ha : v.active = l.active)
    (hb : EqOn v.back (w ∘ l.back) l.active)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ b, Moves (probes dom p Y) (inlet c)ᶜ C b ∧
      ∀ x ∈ C, dist (b x) (w x) < ε) :
    Links dom c Y p.u l v := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b hmove he using fun n => hw (δ n) (by unfold δ; positivity)
  apply Links.limit (fun n => probe_word hY hc hi (hmove n) l hm) (fun _ => ha.symm)
  intro x hx
  rw [ha] at hx
  rw [hb hx]
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n _ (hm hx)).le) hδ)

end SingleControl.Signed
