module

public import SingleControl.CollarGronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Concatenation with full leg traces and inverse orientation
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

/-- A clock factor is included so that a single estimate can be used for
both forward transport and tracing a given transport backwards. -/
inductive Directed (r : ℝ) (b : Plane) (C : Set Plane) :
    List (Leg U) → Plane → Plane → Prop where
  | nil {x} (hx : x ∈ C) : Directed r b C [] x x
  | leg (l : Leg U) (u : ℝ → Plane)
      (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (r • l.velocity b (u t)) t)
      (hc : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ C) : Directed r b C [l] (u 0) (u 1)
  | append {A B x y z} (h : Directed r b C A x y) (k : Directed r b C B y z) :
      Directed r b C (A ++ B) x z

/-- Exact physical paths, including every point of every elementary leg.
Execution with r = 1 uses only nonnegative multipliers and positive times. -/
inductive Walk (r : ℝ) (D : Set Plane) :
    List (Action w f Ω) → Plane → Plane → Prop where
  | nil {x} (hx : x ∈ D) : Walk r D [] x x
  | leg (a : Action w f Ω) (x : Plane) (hc : ∀ t ∈ Icc (0:ℝ) 1, a.path r x t ∈ D) :
      Walk r D [a] x (a.path r x 1)
  | append {A B x y z} (h : Walk r D A x y) (k : Walk r D B y z) :
      Walk r D (A ++ B) x z

variable {A : List (Action w f Ω)} {r : ℝ} {C D : Set Plane} {b x y : Plane}
  {W : List (Leg U)}

theorem forward (h : Route b C W x y) : Directed 1 b C W x y := by
  induction h with
  | nil hx => exact .nil hx
  | leg l u hu hc => exact .leg l u (by simpa using hu) hc
  | append _ _ ih ih' => exact ih.append ih'

theorem backward (h : Route b C W x y) : Directed (-1) b C W.reverse y x := by
  induction h with
  | nil hx => exact .nil hx
  | leg l u hu hc =>
    let v := fun t => u (1-t)
    have ht (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    have hv (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt v ((-1:ℝ) • l.velocity b (v t)) t :=
      (hu _ (ht t h)).scomp t ((hasDerivAt_id' t).const_sub 1)
    simpa [v] using Directed.leg (r := -1) (b := b) (C := C) l v hv
      (fun t h => hc _ (ht t h))
  | append _ _ ih ih' => rw [List.reverse_append]; exact ih'.append ih

namespace Walk

theorem mono (h : Walk r D A x y) (hs : D ⊆ C) : Walk r C A x y := by
  induction h with
  | nil hx => exact .nil (hs hx)
  | leg a x hc => exact .leg a x (fun t ht => hs (hc t ht))
  | append _ _ ih ih' => exact ih.append ih'

theorem ends (h : Walk r D A x y) : x ∈ D ∧ y ∈ D := by
  induction h with
  | nil hx => exact ⟨hx,hx⟩
  | leg a x hc =>
    exact ⟨by simpa [a.start] using hc 0 (left_mem_Icc.mpr zero_le_one),
      hc 1 (right_mem_Icc.mpr zero_le_one)⟩
  | append _ _ ih ih' => exact ⟨ih.1,ih'.2⟩

theorem finish (h : Walk r D A x y) : A.foldl (fun v a => a.flow.Φ r v) x = y := by
  induction h with
  | nil _ => rfl
  | leg a x _ => simp [Action.path]
  | append _ _ ih ih' => rw [List.foldl_append,ih,ih']

theorem reverse (h : Walk r D A x y) : Walk (-r) D A.reverse y x := by
  induction h with
  | nil hx => exact .nil hx
  | leg a x hc =>
    have he (t : ℝ) : a.path (-r) (a.path r x 1) t = a.path r x (1-t) := by
      rw [Action.path,Action.path,← a.flow.group,Action.path]
      congr 2
      ring
    have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a.path (-r) (a.path r x 1) t ∈ D := by
      rw [he]
      exact hc _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have hg := Walk.leg a _ hf
    rw [he,sub_self,a.start] at hg
    exact hg
  | append _ _ ih ih' => rw [List.reverse_append];exact ih'.append ih

end Walk
end SingleControl.CollarWave
