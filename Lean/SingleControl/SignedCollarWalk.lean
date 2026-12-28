module
public import SingleControl.SignedCollar

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical realization of a complete collar walk -/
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


open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}


variable {A A' : List (Action w f Ω)} {x y : Plane}

/-- A list of positive physical actions in reverse execution order. -/
def waves (A : List (Action w f Ω)) (x : Plane) :=
  A.foldl (fun z a => a.flow.Φ (-1) z) x

def sweep (D : Set Plane) : List (Action w f Ω) → Plane → Prop
  | [], x => x ∈ D
  | a :: A, x => (∀ t ∈ Icc (0:ℝ) 1, a.path (-1) x t ∈ D) ∧ sweep D A (a.flow.Φ (-1) x)

theorem sweep_append (h : sweep D A x) (h' : sweep D A' (waves A x)) :
    sweep D (A ++ A') x := by
  induction A generalizing x with
  | nil => exact h'
  | cons a A ih => exact ⟨h.1,ih h.2 h'⟩

theorem sweep_of_walk (h : Walk (-1) D A x y) : sweep D A x := by
  induction h with
  | nil hx => exact hx
  | leg a x hc =>
    exact ⟨hc,by simpa only [Action.path,mul_one,sweep] using hc 1 (right_mem_Icc.mpr zero_le_one)⟩
  | append h₁ _ h₁' h₂' =>
    apply sweep_append h₁'
    rw [waves,h₁.finish]
    exact h₂'

theorem walk_of_sweep (h : sweep D A x) : Walk (-1) D A x (waves A x) := by
  induction A generalizing x with
  | nil => exact .nil h
  | cons a A ih =>
    have h' := Walk.leg (r := -1) (D := D) a x h.1
    rw [Action.path,mul_one] at h'
    exact h'.append (ih h.2)

theorem sweep_move (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    {A : List (Action (a₀.standard B ho hi) f Ω)} (hc : IsCompact C)
    (hC : C ⊆ closure Ω) (hs : ∀ x ∈ C, sweep (inlet c)ᶜ A x) :
    Move dom p Y C (waves A) ∧ MapsTo (waves A) C (closure Ω) := by
  induction A generalizing C with
  | nil => exact ⟨identity dom p Y C,fun _ hx => hC hx⟩
  | cons a A ih =>
    obtain ⟨hm,hp⟩ := wave_move (dom := dom) hY b a hc hC (fun x hx => (hs x hx).1)
    have hs' : ∀ x ∈ a.flow.Φ (-1) '' C, sweep (inlet c)ᶜ A x := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hs x hx).2
    obtain ⟨hm',hp'⟩ := ih (hc.image hm.cont) (image_subset_iff.mpr hp) hs'
    exact ⟨hm.comp hm',fun _ hx => hp' (mem_image_of_mem _ hx)⟩

theorem collar_move (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    {A : List (Action (a₀.standard B ho hi) f Ω)} (hc : IsCompact C)
    (hC : C ⊆ closure Ω) (hs : ∀ x ∈ C, ∃ y, Walk (-1) (inlet c)ᶜ A x y) :
    Move dom p Y C (waves A) ∧ MapsTo (waves A) C (closure Ω) :=
  sweep_move hY b hc hC (fun x hx => sweep_of_walk (hs x hx).choose_spec)

end SingleControl.Signed
