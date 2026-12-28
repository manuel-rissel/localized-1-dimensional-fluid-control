module
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Signed elementary flows with both slow coordinates frozen

The state consists of three parameters (weight, level, depth shift parameter)
and the lifted position
(angle, depth). A list of signed legs is common to all initial states.
-/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word

open Set Filter Metric
open scoped Topology ContDiff

abbrev Param := (ℝ × ℝ) × ℝ
abbrev E := Param × (ℝ × ℝ)
abbrev VF := E → E
abbrev Script := List (VF × ℝ)

/-- Each entire leg must stay inside the prescribed set. -/
inductive Run (S : Set VF) (C : Set E) : Script → E → E → Prop where
  | nil {x} (hx : x ∈ C) : Run S C [] x x
  | leg {X : VF} (hX : X ∈ S) (a : ℝ) (u : ℝ → E)
      (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (a • X (u t)) t)
      (hc : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ C) : Run S C [(X,a)] (u 0) (u 1)
  | append {A B x y z} (h : Run S C A x y) (k : Run S C B y z) :
      Run S C (A ++ B) x z

theorem Run.mono {S : Set VF} {C D : Set E} {W : Script} {x y : E}
    (h : Run S C W x y) (hd : C ⊆ D) : Run S D W x y := by
  induction h with
  | nil hx => exact .nil (hd hx)
  | leg hX a u hu hc => exact .leg hX a u hu fun t ht => hd (hc t ht)
  | append _ _ ih ik => exact ih.append ik

def Step (S : Set VF) (X : VF) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∃ W : Script, ∀ x : E, ‖x‖ ≤ R → ∃ y : E,
      Run S (ball x ε) W x y ∧ dist y (x + s • X x) ≤ ε*s

def Realizes (S : Set VF) (X : VF) : Prop := ∀ a : ℝ, Step S (a • X)

def quad (X : VF) (s : ℝ) (x : E) :=
  x + s • X x + (s^2 / 2) • fderiv ℝ X x (X x)

def Second (S : Set VF) (X : VF) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∃ W : Script, ∀ x : E, ‖x‖ ≤ R → ∃ y : E,
      Run S (ball x ε) W x y ∧ dist y (quad X s x) ≤ ε*s^2

end SingleControl.WavePacket.Word
