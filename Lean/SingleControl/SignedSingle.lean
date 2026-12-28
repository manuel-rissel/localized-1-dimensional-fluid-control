module
public import SingleControl.SignedLinks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strong comparison through one arbitrary signed source leg -/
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

/-- Precompose an accepted backward path with one further word.
The active set never changes. -/
def through (dom : Domain Ω Γ) (hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E))
    (l : Cut.Passage Ω) (hl : MapsTo l.back l.active C)
    (h : Moves (SingleControl.Chart.sources Ω E) (inlet c)ᶜ C w) : Cut.Passage Ω where
  active := l.active
  back := w ∘ l.back
  meas := l.meas
  area := (SingleControl.Chart.word_area h).comp l.area
  stays := fun _ hx => SingleControl.Chart.word_inside dom (inlet_closed c).isOpen_compl hd h
    ⟨hl hx,l.stays hx⟩


theorem Approximable.approximate (g : Extension.Flow K ψ)
    (h : Approximable dom c Y φ g.Z t) (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (hd : Disjoint (inlet c)ᶜ (frontier Ω ∩ E))
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) (he : 0 < ε) :
    ∃ v : Cut.Passage Ω, Links dom c Y φ l v ∧ v.active = l.active ∧
      ∀ x ∈ l.active, dist (v.back x) (g.Φ t (l.back x)) < ε := by
  obtain ⟨χ,B,r,hr,hB,hplay,hclose⟩ := h.flow (g := g) hg hd hc hi hs he
  have hmove : Moves (SingleControl.Chart.sources Ω (inlet c)) (inlet c)ᶜ C (B.Φ (-r)) :=
    .flow B hB (-r) fun x hx b hb => (hclose _ hx).1 b (by
      rwa [abs_neg,abs_of_pos hr] at hb)
  let v := through dom (disjoint_compl_left.mono_right inter_subset_right) l hm hmove
  have hs' (b) (hb : b ∈ Icc 0 r) (x) (hx : x ∈ C) : B.Φ (-b) x ∉ inlet c :=
    (hclose _ hx).1 _ (by rw [abs_neg,abs_of_nonneg hb.1]; exact hb.2)
  exact ⟨v,hplay C hc hs' l v rfl (fun _ _ => rfl) hm,rfl,fun _ hx => (hclose _ (hm hx)).2⟩

theorem approximate (hw : WeightedControl dom p Y p.u) (hl : LocalTraces dom c Y p.u)
    (hp : Patch dom p Y E) (g : Extension.Flow K ψ)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) (he : 0 < ε) :
    ∃ v : Cut.Passage Ω, Links dom c Y p.u l v ∧ v.active = l.active ∧
      ∀ x ∈ l.active, dist (v.back x) (g.Φ t (l.back x)) < ε := by
  obtain ⟨f,hf,M,_,hbound⟩ := baseline hw hl
  have h : Approximable dom c Y p.u g.Z t := ⟨M,fun _ hr => perturb hw hp hf hbound hg t hr⟩
  exact h.approximate g hg (patch_disjoint hp) hc hi hs l hm he

theorem one (hw : WeightedControl dom p Y p.u) (hl : LocalTraces dom c Y p.u)
    (hp : Patch dom p Y E) (g : Extension.Flow K ψ)
    (hg : g.Z ∈ SingleControl.Chart.sources Ω E)
    (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → g.Φ b x ∉ inlet c)
    (l : Cut.Passage Ω) (hm : MapsTo l.back l.active C) :
    Links dom c Y p.u l
      (through dom (patch_disjoint hp) l hm (.flow g hg t hs)) := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv ha he using fun n => approximate hw hl hp g hg hc hi hs l hm
    (show 0 < δ n by unfold δ; positivity)
  apply Links.limit (v := through dom (patch_disjoint hp) l hm (.flow g hg t hs)) hv ha
  intro x hx
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n x hx).le) hδ)

end SingleControl.Signed
