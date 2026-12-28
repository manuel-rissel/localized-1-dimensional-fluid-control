module

public import SingleControl.CollarClearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Freezing levels through finite words with arbitrary concatenations
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 900000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {P : Projection w z f R} {x₀ x y v : Plane} {r K C D κ : ℝ}
  {W : List (Leg U)} {S : Set Plane}

/-- Error constant after n successive legs. It depends on the word,
the common Lipschitz and speed bound K, and the initial allowance C. -/
def budget (K : ℝ) (n : ℕ) (C : ℝ) : ℝ := (growth K)^[n] C

theorem budget_add (K : ℝ) (n m : ℕ) (C : ℝ) :
    budget K (n+m) C = budget K m (budget K n C) := by
  rw [add_comm]
  exact Function.iterate_add_apply _ _ _ _

theorem budget_mono (hK : 0 ≤ K) (C : ℝ) : Monotone (fun n : ℕ => budget K n C) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [budget_add]
  exact grow hK _

theorem le_budget (hK : 0 ≤ K) (n : ℕ) (C : ℝ) : C ≤ budget K n C :=
  budget_mono hK C (Nat.zero_le n)

/-- The entire physical word remains inside the fluid and its enlarged
collar. Each point of its trace shadows some point of the model set. -/
def shadow (P : Projection w z f R) (Ω : Set Plane) (h : ℝ)
    (x₀ : Plane) (C : ℝ) (S : Set Plane) :=
  {x | x ∈ Ω ∩ shell f (R/4) ∧ ∃ y ∈ S, Close P h x₀ C x y}

theorem shadow_mono (P : Projection w z f R) (Ω : Set Plane) (x₀ : Plane)
    (hh : 0 < h) (he : C ≤ D) (S : Set Plane) :
    shadow P Ω h x₀ C S ⊆ shadow P Ω h x₀ D S := by
  rintro _ ⟨hx,y,hy,hd⟩
  exact ⟨hx,y,hy,hd.mono hh he⟩

def Ready (P : Projection w z f R) (h K : ℝ) (a : Leg U → Action w f Ω) (W : List (Leg U)) :=
  ∀ l ∈ W, Suitable P h K l (a l)

theorem Directed.trace (b : Band f Ω E δ R) (hh : 0 < h) (hr : |r| ≤ 1) (hK : 0 ≤ K)
    (hκ : 0 < κ) (hs : ∀ y ∈ S, κ ≤ y.2)
    (a : Leg U → Action w f Ω) (route : Directed r (P.B x₀) S W y v)
    (ha : Ready P h K a W) (hC : 0 ≤ C) (m : Room P Ω h x₀ κ (budget K W.length C))
    (hx : Close P h x₀ C x y) :
    ∃ x', Walk r (shadow P Ω h x₀ (budget K W.length C) S) (W.map a) x x' ∧
      Close P h x₀ (budget K W.length C) x' v := by
  induction route generalizing C x with
  | nil hy => exact ⟨x,.nil ⟨m.safe b hh hx (hs _ hy),_,hy,hx⟩,hx⟩
  | leg l u hu hc =>
    have hg := (ha l (by simp)).clearance b hh hr hK hC hκ m hu
      (fun t ht => hs _ (hc t ht)) hx
    exact ⟨_,.leg (a l) x (fun t ht => ⟨(hg t ht).1,u t,hc t ht,(hg t ht).2⟩),
      (hg 1 (right_mem_Icc.mpr zero_le_one)).2⟩
  | @append A B y z v h₁ h₂ ih ig =>
    have ha₁ : Ready P h K a A := fun l hl => ha l (List.mem_append_left _ hl)
    have ha₂ : Ready P h K a B := fun l hl => ha l (List.mem_append_right _ hl)
    rw [List.length_append,budget_add] at m
    rw [List.length_append,budget_add,List.map_append]
    have he := le_budget hK B.length (budget K A.length C)
    obtain ⟨x',hp,hx'⟩ := ih ha₁ hC (m.mono hh he) hx
    obtain ⟨x'',hq,hx''⟩ := ig ha₂ (hC.trans (le_budget hK _ _)) m hx'
    exact ⟨x'',(hp.mono (shadow_mono P Ω x₀ hh he S)).append hq,hx''⟩

end SingleControl.CollarWave
