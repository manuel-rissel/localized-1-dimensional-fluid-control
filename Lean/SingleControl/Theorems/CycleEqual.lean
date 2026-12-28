module
public import SingleControl.Theorems.CycleSeparate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Genuine smooth passages of a common length on each original reversal slot -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open SingleControl.Reversal SingleControl.Pulse SingleControl.TransportBridge
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {a b d e t T κ δ σ w η ε L ν : ℝ} {A : Type} [TopologicalSpace A]
  {C D : A → ℝ → ℝ} {α β χ : ℝ → ℝ}


/-- All cycles in a family use the same strictly positive flux. Each
half is smooth and compactly supported within its own open time slot.
The common partition is by whole cycles. -/
inductive EqualCycles (η σ : ℝ) {A : Type} : ℝ → ℝ → (A → ℝ → ℝ) → Prop
  | idle (hη : 0 < η) (a : ℝ) : EqualCycles η σ a a (0 : A → ℝ → ℝ)
  | pair {a d e : ℝ} {C : A → ℝ → ℝ} (ha : 0 ≤ a) (hw : 0 < σ) (he : e+e < η)
      (split : ∀ i, ∃ t ∈ Ioo a d, ∃ l r, C i = l+r ∧
        Piece a t σ e l ∧ Piece t d (-σ) e r) : EqualCycles η σ a d C
  | append {a b d : ℝ} {C D : A → ℝ → ℝ}
      (h : EqualCycles η σ a b C) (h' : EqualCycles η σ b d D) : EqualCycles η σ a d (C + D)

omit [TopologicalSpace A] in
theorem EqualCycles.get (h : EqualCycles η σ a b C) (i : A) : Playback.Cycles η a b (C i) := by
  induction h with
  | idle hη a => exact .idle hη _
  | pair ha hw he split =>
    obtain ⟨t,ht,l,r,heq,hl,hr⟩ := split i
    rw [heq]
    exact .pair ha ht.1 ht.2 hw he hl hr
  | append _ _ ih ih' => exact ih.append ih'

omit [TopologicalSpace A] in
theorem EqualCycles.scale (h : EqualCycles η σ a b C) (hν : 0 < ν) :
    EqualCycles η σ (a/ν) (b/ν) (fun i => amplitude ν (C i)) := by
  induction h with
  | idle hη a =>
    rw [show (fun i => amplitude ν ((0 : A → ℝ → ℝ) i)) = 0 by funext; simp [amplitude]]
    exact .idle hη _
  | pair ha hw he split =>
    refine .pair (div_nonneg ha hν.le) hw he ?_
    intro i
    obtain ⟨t,ht,l,r,heq,hl,hr⟩ := split i
    refine ⟨t/ν,⟨div_lt_div_of_pos_right ht.1 hν,div_lt_div_of_pos_right ht.2 hν⟩,
      _,_,?_,Playback.divide_piece hl hν,Playback.divide_piece hr hν⟩
    rw [heq,amplitude_add]
  | append h h' ih ih' =>
    simp only [Pi.add_apply,amplitude_add]
    exact ih.append ih'

theorem Divided.ordered (h : Divided η σ a b C) : a ≤ b := by
  induction h with
  | idle => exact le_rfl
  | pair _ hab hbd => exact (hab.trans hbd).le
  | append _ _ ih ih' => exact ih.trans ih'

theorem Divided.train (h : Divided η σ a b C) (hw : 0 < σ) : Train η a b C := by
  induction h with
  | idle hη a => exact .idle hη _
  | pair ha hab hbd hc hs he hin hout _ =>
    exact .pair ha hab hbd hc (fun i => hw.trans (hs i)) he hin hout
  | append _ _ ih ih' => exact ih.append ih'

theorem Divided.smooth (hd : Divided ε κ a b C) (ha : 0 ≤ a) (hm : Mask κ δ χ)
    (hδ : 0 < δ) (hk : δ < κ) (hb : 4*ε ≤ η) :
    EqualCycles η (flatten χ κ) a b (fun i => trim χ (C i)) := by
  induction hd with
  | idle hε a =>
    rw [show (fun i => trim χ ((0 : A → ℝ → ℝ) i)) = 0 by funext; simp [trim]]
    exact .idle (by linarith) _
  | @pair a b d e W C D ha' hab hbd _ _ he hin hout cut =>
    refine .pair (e := (e+e)+(e+e)) ha' (hm.level hk).1 (by linarith) ?_
    intro i
    have hp := (hin i).add (hout i) ha' hab.le hbd.le
    rw [add_neg_cancel] at hp
    obtain ⟨t,ht,ht',_⟩ := (cut i).seam
    rw [between hp.smooth.continuous,hp.prior ha' le_rfl,sub_zero] at ht'
    have hq := hm.trim_piece hp
    rw [hm.flatten_left le_rfl] at hq
    have ht'' : t ∈ Ioo a d := ⟨ht.1,ht.2.trans hbd⟩
    exact ⟨t,ht'',split_silent hq ha' ht'' (hm.silent hp.smooth.continuous ht')
      ((hm.primitive_trim hp.smooth _).trans (congrArg _ ht'))⟩
  | @append a b d C D h h' ih ih' =>
    have hb' := ha.trans h.ordered
    have h₁ := (h.train (hδ.trans hk)).get
    have h₂ := (h'.train (hδ.trans hk)).get
    have he : (fun i => trim χ ((C+D) i)) = (fun i => trim χ (C i)) +
        (fun i => trim χ (D i)) :=
      funext fun i => trim_join χ (Piece.of_admissible ((h₁ i).admissible ha))
        (Piece.of_admissible ((h₂ i).admissible hb')) hb'
    rw [he]
    exact (ih ha).append (ih' hb')

/-- One common length for all slots in all parameters, with a smooth
individual control compactly supported in each of the two open passages. -/
def SmoothPassages (a b L η : ℝ) (C : A → ℝ → ℝ) : Prop :=
  ∃ σ ∈ Ioo 0 (η/2), ∃ r s : ℝ, a ≤ r ∧ r ≤ s ∧ s ≤ b ∧ ∃ γ δ,
    EqualCycles (η/2) σ r s γ ∧ Window s b L (η/2) δ ∧ ∀ i, C i = γ i + δ

omit [TopologicalSpace A] in
theorem SmoothPassages.scale (h : SmoothPassages (ν*a) (ν*b) L η C) (hν : 0 < ν) :
    SmoothPassages a b L η (fun i => amplitude ν (C i)) := by
  obtain ⟨σ,hσ,r,s,hr,hs,hst,γ,δ,hγ,hδ,he⟩ := h
  refine ⟨σ,hσ,r/ν,s/ν,(le_div_iff₀' hν).mpr hr,
    div_le_div_of_nonneg_right hs hν.le,(div_le_iff₀' hν).mpr hst,_,_,hγ.scale hν,
    Window.scale (α := δ) ?_ hν,?_⟩
  · rwa [mul_div_cancel₀ _ hν.ne']
  intro i
  simp only [he,amplitude_add]

theorem enlarge (h : Window a b L ε α) (he : ε ≤ η) : Window a b L η α :=
  ⟨{h.piece with bound := fun t ht => (h.piece.bound t ht).trans (add_le_add le_rfl he)},
    fun t ht => (h.upper t ht).trans he⟩

theorem Schedule.trim [CompactSpace A] (h : Schedule a b L (η/4) C)
    (ha : 0 ≤ a) (hη : 0 < η) (hL : 0 ≤ L) :
    ∃ κ > 0, ∀ δ ∈ Ioo 0 κ, ∀ χ, Mask κ δ χ →
      Timeline a b L η (fun i => Common.trim χ (C i)) ∧
      SmoothPassages a b L η (fun i => Common.trim χ (C i)) := by
  obtain ⟨κ,hκ,r,s,hr,hs,hst,γ,β,hγ,hd,hβ,he⟩ := h.passages (by positivity)
  refine ⟨κ,hκ.1,fun δ hδ χ hm => ?_⟩
  have raw := hd.smooth (ha.trans hr) hm hδ.1 hδ.2 (η := η/2) (by linarith)
  have last := enlarge (hm.trim_window hβ hL) (show η/4/2 ≤ η/2 by linarith)
  have sum (i : A) : Common.trim χ (C i) = Common.trim χ (γ i) + Common.trim χ β := by
    rw [he]
    exact trim_join χ (Piece.of_admissible ((hγ.get i).admissible (ha.trans hr)))
      hβ.piece ((ha.trans hr).trans hs)
  refine ⟨⟨hm.family h.signals,fun i => ⟨?_,r,s,hr,hs,hst,_,_,raw.get i,last,sum i⟩⟩,
    flatten χ κ,⟨(hm.level hδ.2).1,(hm.level hδ.2).2.trans_lt (by linarith [hκ.2])⟩,
    r,s,hr,hs,hst,_,_,raw,last,sum⟩
  exact enlarge (hm.trim_window (h.valid i).toWindow hL) (by linarith)

end SingleControl.ClearanceBridge.Vary.Common
