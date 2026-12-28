module
public import SingleControl.SignedCollarKick

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Literal reverse order for the physical maps -/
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


variable {m : Cut.OutwardLift p Y} {I : Set ℝ} {ℓ ℓ' : ℝ}
  {A A' : List (Action (a₀.standard B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}


variable {Q : List (Action w f Ω)} {x y : Plane}

def forward_waves (A : List (Action w f Ω)) (x : Plane) :=
  A.foldl (fun z a => a.flow.Φ 1 z) x

theorem waves_left (A : List (Action w f Ω)) (x : Plane) :
    waves A.reverse (forward_waves A x) = x := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih =>
    change waves (a :: A).reverse (forward_waves A (a.flow.Φ 1 x)) = x
    rw [List.reverse_cons,waves,List.foldl_append]
    change a.flow.Φ (-1) (waves A.reverse (forward_waves A (a.flow.Φ 1 x))) = x
    rw [ih,← a.flow.group,neg_add_cancel,a.flow.identity]

theorem waves_right (A : List (Action w f Ω)) (x : Plane) :
    forward_waves A (waves A.reverse x) = x := by
  induction A generalizing x with
  | nil => rfl
  | cons a A ih =>
    rw [List.reverse_cons,waves,List.foldl_append]
    change forward_waves A (a.flow.Φ 1 (a.flow.Φ (-1) (waves A.reverse x))) = x
    rw [← a.flow.group,add_neg_cancel,a.flow.identity,ih]

theorem reverse_walk (h : Walk 1 D Q x y) :
    Walk (-1) D Q.reverse y x ∧ waves Q.reverse y = x :=
  ⟨h.reverse,h.reverse.finish⟩

theorem forward_walk (h : Walk (-1) D Q.reverse x y) :
    Walk 1 D Q y x ∧ forward_waves Q y = x := by
  have h' := h.reverse
  rw [neg_neg,List.reverse_reverse] at h'
  exact ⟨h',h'.finish⟩

/-- Execute the physical probe fields in the opposite order to the
backward diagnostic list, with the sign of the clock reversed. -/
def advance (dom : Domain Ω Γ) (p : Densities c) : List (Probe I × ℝ) → Plane → Plane
  | [] => id
  | (k,t) :: P => (motion dom p k).Φ (-t) ∘ advance dom p P

theorem advance_walk (P : List (Probe I × ℝ)) (x : Plane) :
    advance dom p P (walk dom p P x) = x := by
  induction P generalizing x with
  | nil => rfl
  | cons k P ih =>
    obtain ⟨k,t⟩ := k
    rw [advance,walk,Function.comp_apply,Function.comp_apply,ih,← (motion dom p k).group,
      neg_add_cancel,(motion dom p k).identity]

theorem walk_advance (P : List (Probe I × ℝ)) (x : Plane) :
    walk dom p P (advance dom p P x) = x := by
  induction P generalizing x with
  | nil => rfl
  | cons k P ih =>
    obtain ⟨k,t⟩ := k
    rw [advance,walk,Function.comp_apply,Function.comp_apply,← (motion dom p k).group,
      add_neg_cancel,(motion dom p k).identity,ih]

end SingleControl.Signed
