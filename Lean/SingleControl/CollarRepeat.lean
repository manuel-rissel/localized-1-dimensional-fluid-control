module

public import SingleControl.CollarExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tracking a repeated command in a sequence of moving comparison sets
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 850000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {n : ℕ} {K κ : ℝ} {W : List (Leg U)} {a : Leg U → Action w f Ω}
  {x₀ : Plane} {P : Projection w z f R}

def steps (A : List (Action w f Ω)) (x₀ : Plane) : ℕ → Plane
  | 0 => x₀
  | i+1 => A.foldl (fun x op => op.flow.Φ 1 x) (steps A x₀ i)

theorem repeat_track (b : Band f Ω E δ R) (hh : 0 < h) (hK : 0 ≤ K)
    (hκ : 0 < κ) (ha : Ready P h K a W)
    (m : Room P Ω h x₀ κ (budget K (W.length*n) 0))
    {y : ℕ → Plane} {S : ℕ → Set Plane} (hy : Close P h x₀ 0 x₀ (y 0))
    (hc : ∀ i < n, ∀ v ∈ S i, κ ≤ v.2)
    (hr : ∀ i < n, Route (P.B x₀) (S i) W (y i) (y (i+1))) :
    let A := W.map a
    let M := budget K (W.length*n) 0
    (∀ i ≤ n, Close P h x₀ M (steps A x₀ i) (y i)) ∧
    (∀ i < n, Walk 1 (shadow P Ω h x₀ M (S i)) A (steps A x₀ i) (steps A x₀ (i+1))) := by
  let A := W.map a
  let v := steps A x₀
  let C := fun i => budget K (W.length*i) 0
  have hm (i : ℕ) (hi : i ≤ n) : C i ≤ C n :=
    budget_mono hK _ (Nat.mul_le_mul_left W.length hi)
  have h₁ (i : ℕ) (hi : i < n) (hv : Close P h x₀ (C i) (v i) (y i)) :
      Walk 1 (shadow P Ω h x₀ (C (i+1)) (S i)) A (v i) (v (i+1)) ∧
      Close P h x₀ (C (i+1)) (v (i+1)) (y (i+1)) := by
    have ht : C (i+1) = budget K W.length (C i) := by
      unfold C
      rw [Nat.mul_succ,budget_add]
    have he := m.mono hh (hm (i+1) hi)
    rw [ht] at he ⊢
    obtain ⟨x',hp,hx⟩ := (forward (hr i hi)).trace b hh (by simp) hK hκ (hc i hi) a ha
      (le_budget hK _ 0) he hv
    have hf : v (i+1) = x' := hp.finish
    rw [hf]
    exact ⟨hp,hx⟩
  have h₂ (i : ℕ) (hi : i ≤ n) : Close P h x₀ (C i) (v i) (y i) := by
    induction i with
    | zero => simpa [C,v,steps,budget] using hy
    | succ i ih => exact (h₁ i hi (ih (Nat.le_of_succ_le hi))).2
  exact ⟨fun i hi => (h₂ _ hi).mono hh (hm _ hi),
    fun i hi => (h₁ i hi (h₂ i hi.le)).1.mono (shadow_mono P Ω x₀ hh (hm _ hi) (S i))⟩

theorem endpoint_mem {A : List (Action w f Ω)} {D : ℕ → Set Plane} {n : ℕ}
    (hn : 0 < n) (ht : ∀ i < n, Walk 1 (D i) A (steps A x₀ i) (steps A x₀ (i+1))) :
    ∃ i < n, steps A x₀ n ∈ D i := by
  cases n with
  | zero => exact False.elim (lt_irrefl _ hn)
  | succ n => exact ⟨n,Nat.lt_succ_self n,(ht n (Nat.lt_succ_self n)).ends.2⟩

end SingleControl.CollarWave
