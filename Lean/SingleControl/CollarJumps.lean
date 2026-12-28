module

public import SingleControl.CollarWalkBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Surviving physical legs produce symmetric endpoint jumps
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
variable {x₀ x y : Plane} {P : Projection w z f R} {A : List (Action w f Ω)}
  {a : Leg U → Action w f Ω} {W : List (Leg U)} {D : Set Plane}
  {r K C M ε : ℝ}

def closedSet (f : Frame L) (Ω : Set Plane) (R M h : ℝ) (x₀ : Plane) :=
  {x | x ∈ closure Ω ∧ x ∈ shell f (R/4) ∧ dist x x₀ ≤ M*h}

def JumpReady (P : Projection w z f R) (K M ε h : ℝ) (Ω : Set Plane) (l : Leg U) :=
  ∀ A : Action w f Ω, Suitable P h K l A → ∀ x₀ ∈ Ω, ∀ x,
    (∀ t ∈ Icc (0:ℝ) 1, A.path 1 x t ∈ closedSet f Ω R M h x₀) →
    PacketCut.Jumps (P.B x₀) ε [l] (P.scaled h x) (P.scaled h (A.path 1 x 1))

theorem eventual_jump (P : Projection w z f R) (b : Band f Ω E δ R) (l : Leg U)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, JumpReady P K M ε h Ω l := by
  obtain ⟨B,hB⟩ := b.tube.compact.exists_bound_of_continuousOn P.smB.continuous.continuousOn
  have he := Auxiliary.eventual_route l B (show 0 ≤ K+K*M by positivity) hε
  filter_upwards [eventually_small,he] with h hh ht
  intro A ha x₀ hx₀ x hs
  let g := fun t => P.scaled h (A.path 1 x t)
  let g' := fun t => P.rate h A.flow.Z (A.path 1 x t)
  have hd (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (g' t) t := by
    have hd := A.scaled_deriv P h 1 x t
    rw [one_smul] at hd
    exact hd
  obtain ⟨v,hr,hv⟩ := ht _ (hB x₀ (subset_closure hx₀)) g g' hd
    (fun t h => ha.frozen_bound b hh.1 hK hx₀ (hs t h).1 (hs t h).2.1 (hs t h).2.2)
    (fun t h => P.closed_depth b hh.1 (hs t h).1 (hs t h).2.1)
  have h₀ : g 0 = P.scaled h x := by simp [g,A.start]
  rw [h₀] at hr
  exact .leg l (by simpa using hε.le) hr hv

theorem eventually_jumps (P : Projection w z f R) (b : Band f Ω E δ R)
    (W : List (Leg U)) (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ l ∈ W, JumpReady P K M ε h Ω l := by
  induction W with
  | nil => exact Eventually.of_forall (fun _ l hl => by simp at hl)
  | cons l W ih =>
    filter_upwards [ih,eventual_jump P b l hK hM hε] with h ht he
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · exact he
    exact ht k h

theorem surviving (ha : Ready P h K a W) (hx₀ : x₀ ∈ Ω)
    (he : ∀ l ∈ W, JumpReady P K M ε h Ω l)
    (rev : Bool) (hw : Walk (orientation rev) (closedSet f Ω R M h x₀)
      (physicalOrder rev (W.map a)) x y) :
    PacketCut.Jumps (P.B x₀) ε (modelOrder rev W) (P.scaled h x) (P.scaled h y) := by
  have h₁ {x y} (h' : Walk 1 (closedSet f Ω R M h x₀) (W.map a) x y) :
      PacketCut.Jumps (P.B x₀) ε W (P.scaled h x) (P.scaled h y) :=
    h'.jumps rfl (fun l hl x _ => he l hl _ (ha _ hl) _ hx₀ x)
  cases rev
  · exact h₁ hw
  have ht := hw.reverse
  simp only [orientation,physicalOrder,ite_true,neg_neg,List.reverse_reverse] at ht
  exact (h₁ ht).reverse

end SingleControl.CollarWave
