module
public import SingleControl.ClearanceTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common finite partition of the parameterized reversal trains -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary.Common
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d e σ w η ε : ℝ} {A : Type} [TopologicalSpace A]
  {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {X Z : C(K,Scalar Ω)} {F : C(K,Drive Ω T)}

open SingleControl.ClearanceBridge.Playback (Cycles)
variable {C D : A → ℝ → ℝ} {ν : ℝ}

/-- The time slots and the number of slots are independent of the parameter.
Within each slot we retain both genuine compactly supported drives and
the continuous strictly positive flux of the first drive. -/
inductive Train (η : ℝ) {A : Type} [TopologicalSpace A] :
    ℝ → ℝ → (A → ℝ → ℝ) → Prop
  | idle (hη : 0 < η) (a : ℝ) : Train η a a (0 : A → ℝ → ℝ)
  | pair {a b d e : ℝ} {W : A → ℝ} {C D : A → ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d)
      (hc : Continuous W) (hw : ∀ i, 0 < W i) (he : e + e < η)
      (hin : ∀ i, Piece a b (W i) e (C i)) (hout : ∀ i, Piece b d (-W i) e (D i)) :
      Train η a d (C + D)
  | append {a b d : ℝ} {C D : A → ℝ → ℝ} (h : Train η a b C) (h' : Train η b d D) :
      Train η a d (C + D)

theorem Train.get (h : Train η a b C) (i : A) : Cycles η a b (C i) := by
  induction h with
  | idle hη a => exact .idle hη _
  | pair ha hab hbd _ hw he hin hout => exact .pair ha hab hbd (hw i) he (hin i) (hout i)
  | append _ _ ih ih' => exact ih.append ih'

theorem Train.scale (h : Train η a b C) (hν : 0 < ν) :
    Train η (a/ν) (b/ν) (fun i => amplitude ν (C i)) := by
  induction h with
  | idle hη a =>
    rw [show (fun i => amplitude ν ((0 : A → ℝ → ℝ) i)) = 0 by funext; simp [amplitude]]
    exact .idle hη _
  | @pair a b d e W C D ha hab hbd hc hw he h₁ h₂ =>
    simp only [Pi.add_apply,TransportBridge.amplitude_add]
    exact .pair (C := fun i => amplitude ν (C i)) (D := fun i => amplitude ν (D i))
      (div_nonneg ha hν.le) (div_lt_div_of_pos_right hab hν)
      (div_lt_div_of_pos_right hbd hν) hc hw he (fun i => Playback.divide_piece (h₁ i) hν)
      (fun i => Playback.divide_piece (h₂ i) hν)
  | append h h' ih ih' =>
    simp only [Pi.add_apply,TransportBridge.amplitude_add]
    exact ih.append ih'

end SingleControl.ClearanceBridge.Vary.Common
