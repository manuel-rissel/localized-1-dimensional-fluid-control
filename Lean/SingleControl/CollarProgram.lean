module

public import SingleControl.CollarWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# One common program for a finite list of signed legs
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

variable {W : List (Leg U)} {K : Set ℝ} {κ : ℝ}

namespace Wall
variable (w : Wall L U)

def major (l : Leg U) : Major l := Classical.choice (major_exists w.op w.pos l)

def program (b : Band f Ω E δ R) (dom : Domain Ω Γ) (h : ℝ) (l : Leg U) :
    Action w f Ω :=
  Classical.choose (w.action b dom ((w.major l).coeff h) ((w.major l).positive h))

theorem program_coeff (b : Band f Ω E δ R) (dom : Domain Ω Γ) (h : ℝ) (l : Leg U) :
    (w.program b dom h l).coeff = (w.major l).coeff h :=
  Classical.choose_spec (w.action b dom ((w.major l).coeff h) ((w.major l).positive h))

theorem ready (P : Projection w z f R) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (hv : ∀ l ∈ W, w.Matches z (tsupport l.a.toFun)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, Ready P h N (w.program b dom h) W := by
  induction W with
  | nil => exact ⟨0,le_rfl,Eventually.of_forall (fun h l hl => by simp at hl)⟩
  | cons l W ih =>
    obtain ⟨B,hB,hb⟩ := ih (fun l hl => hv l (List.mem_cons_of_mem _ hl))
    obtain ⟨M,hM,hm⟩ := P.suitable b dom (hv l (by simp)) (w.major l)
    refine ⟨max M B,hM.trans (le_max_left _ _),?_⟩
    filter_upwards [hb,hm,eventually_small] with h ht he hh
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hh'
    · exact (he _ (w.program_coeff b dom _ _)).mono hh.1 (le_max_left _ _)
    exact (ht _ hh').mono hh.1 (le_max_right _ _)

end Wall

variable {P : Projection w z f R} {N C : ℝ} {S : Set Plane} {x₀ x y v : Plane}
  {a : Leg U → Action w f Ω}

theorem Ready.reversed (ha : Ready P h N a W) : Ready P h N a W.reverse :=
  fun l hl => ha l (List.mem_reverse.mp hl)

theorem both_directions (b : Band f Ω E δ R) (hh : 0 < h) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hκ : 0 < κ) (hs : ∀ y ∈ S, κ ≤ y.2) (ha : Ready P h N a W)
    (m : Room P Ω h x₀ κ (budget N W.length C)) (route : Route (P.B x₀) S W y v) :
    (Close P h x₀ C x y →
      ∃ x', Walk 1 (shadow P Ω h x₀ (budget N W.length C) S) (W.map a) x x' ∧
        Close P h x₀ (budget N W.length C) x' v) ∧
    (Close P h x₀ C x v →
      ∃ x', Walk (-1) (shadow P Ω h x₀ (budget N W.length C) S) (W.map a).reverse x x' ∧
        Close P h x₀ (budget N W.length C) x' y) := by
  refine ⟨fun hx => (forward route).trace b hh (by simp) hN hκ hs a ha hC m hx,fun hx => ?_⟩
  simpa [List.map_reverse] using (backward route).trace b hh (by simp) hN hκ hs a
    ha.reversed hC (by simpa using m) hx

theorem incident (P : Projection w z f R) (b : Band f Ω E δ R) (hk : w.Matches z K)
    {s : ℝ} (hs : w.q s ∈ K) (hd : d ∈ Ioc 0 (R/8)) (h : ℝ) :
    f.chart s d ∈ Ω ∧ f.chart s d ∈ inner f (R/8) ∧ P.B (f.chart s d) = w.frozen s ∧
    Close P h (f.chart s d) 0 (f.chart s d) (w.location h s d) := by
  have he : |d| ≤ R/8 := by rw [abs_of_pos hd.1]; exact hd.2
  have ht := P.scale_exact hk h s d hs (by linarith [b.positive])
  exact ⟨(b.side s d (by linarith [b.positive])).mpr hd.1,chart_mem f s he,ht.2,
    by constructor <;> simp [ht.1]⟩

end SingleControl.CollarWave
