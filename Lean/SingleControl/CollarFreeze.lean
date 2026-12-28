module

public import SingleControl.CollarProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform frozen-variable comparison in both directions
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

variable {K : Set ℝ} {κ : ℝ}

/-- One simultaneous program for all incident labels in K. No upper bound
on scaled depth is imposed, only the fixed physical collar. -/
theorem freeze (w : Wall L U) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (hc : IsCompact K) (hu : K ⊆ U) (W : List (Leg U)) (hκ : 0 < κ) :
    ∃ (z : Scale L) (P : Projection w z f R) (M : ℝ), w.Matches z K ∧ 0 ≤ M ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, w.q s ∈ K → ∀ d ∈ Ioc 0 (R/8),
    ∀ S : Set Plane, (∀ y ∈ S, κ ≤ y.2) → ∀ y v, Route (w.frozen s) S W y v →
    let x := f.chart s d
    let A := W.map (w.program b dom h)
    (y = w.location h s d → ∃ x', Walk 1 (shadow P Ω h x M S) A x x' ∧
      Close P h x M x' v) ∧
    (v = w.location h s d → ∃ x', Walk (-1) (shadow P Ω h x M S) A.reverse x x' ∧
      Close P h x M x' y) := by
  obtain ⟨z,hz,hv⟩ := w.word_scale hc hu W
  obtain ⟨P⟩ := projection_exists b w z
  obtain ⟨N,hN,hr⟩ := w.ready P b dom hv
  refine ⟨z,P,budget N W.length 0,hz,le_budget hN _ _,?_⟩
  filter_upwards [hr,room_eventually P b (budget N W.length 0) hκ,eventually_small] with h ha hm hh
  intro s hs d hd S hS y v route
  obtain ⟨hx,hi,hb,he⟩ := incident P b hz hs hd h
  rw [← hb] at route
  have ht := both_directions (x := f.chart s d) b hh.1 hN le_rfl hκ hS ha (hm _ hx hi) route
  exact ⟨fun h => ht.1 (h.symm ▸ he),fun h => ht.2 (h.symm ▸ he)⟩

end SingleControl.CollarWave
