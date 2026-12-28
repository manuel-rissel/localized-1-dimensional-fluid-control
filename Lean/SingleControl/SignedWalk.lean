module
public import SingleControl.SignedPermitted

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite probe lists in backward time order -/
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


open SingleControl.Separate
variable {I : Set ℝ} {k : Probe I} {b : List (Probe I × ℝ)}

/-- The first entry acts first on the backward trajectory. -/
def walk (dom : Domain Ω Γ) (p : Densities c) : List (Probe I × ℝ) → Plane → Plane
  | [] => id
  | (k,t) :: b => walk dom p b ∘ (motion dom p k).Φ t

/-- Purely geometric clearance, including both endpoints of the inlet.
The wall components of the backward field are given by motion_components. -/
def clear (dom : Domain Ω Γ) (p : Densities c) (C : Set Plane) :
    List (Probe I × ℝ) → Prop
  | [] => True
  | (k,t) :: b => (∀ x ∈ C, ∀ r, |r| ≤ |t| → (motion dom p k).Φ r x ∉ inlet c) ∧
      clear dom p ((motion dom p k).Φ t '' C) b

def eligible (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (b : List (Probe I × ℝ)) :=
  ∀ z ∈ b, 0 ≤ z.2 ∧ Probe.permitted p (traces dom p Y) z.1

theorem identity (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (C : Set Plane) :
    Move dom p Y C id := by
  refine ⟨continuous_id,MeasurePreserving.id _,fun _ hx => hx.2,?_⟩
  intro l v hm ha hb
  apply Links.limit (fun _ => Links.refl dom c Y p.u l) (fun _ => ha.symm)
  intro x hx
  rw [ha] at hx
  rw [hb hx]
  exact tendsto_const_nhds

theorem permitted_closed (hk : Probe.permitted p (traces dom p Y) k)
    (hi : C ⊆ closure Ω) (ht : 0 ≤ t)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → (motion dom p k).Φ b x ∉ inlet c) :
    MapsTo ((motion dom p k).Φ t) C (closure Ω) := by
  cases k with
  | single q =>
    let g := motion dom p (.single q)
    have hg := positive_source (g := g) (level_weighted dom p q) (fun x hx => g.agree x hx)
    exact SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl
      (disjoint c) (.flow g hg t hs) hi
  | bracket q r h =>
    have hg := level_pair (q := q) (r := r) (dom := dom) (p := p) (Y := Y) hk.1.1 hk.2.1 h
    intro x hx
    refine hg.closed (q := motion dom p (.bracket q r h)) (hi hx) ht ?_
    intro u hu
    exact hs x hx u (by rw [abs_of_nonneg hu.1,abs_of_nonneg ht]; exact hu.2)

theorem walk_move (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (he : eligible dom p Y b) (hs : clear dom p C b) :
    Move dom p Y C (walk dom p b) ∧ MapsTo (walk dom p b) C (closure Ω) := by
  induction b generalizing C with
  | nil => exact ⟨identity dom p Y C,fun _ hx => hi hx⟩
  | cons z b ih =>
    obtain ⟨k,t⟩ := z
    have h := he (k,t) List.mem_cons_self
    have hm := permitted_move hY k h.2 hc hi h.1 hs.1
    have hp := permitted_closed (k := k) h.2 hi h.1 hs.1
    have h' : eligible dom p Y b := fun z hz => he z (List.mem_cons_of_mem _ hz)
    obtain ⟨hf,hg⟩ := ih (hc.image hm.cont) (image_subset_iff.mpr hp) h' hs.2
    exact ⟨hm.comp hf,fun _ hx => hg (mem_image_of_mem _ hx)⟩

end SingleControl.Signed
