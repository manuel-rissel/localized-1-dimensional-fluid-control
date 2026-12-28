module

public import SingleControl.CollarRepeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Transferring all partial paths to physical collar coordinates
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 950000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {n : ℕ} {N κ M ε T s : ℝ} {W : List (Leg U)} {a : Leg U → Action w f Ω}
  {P : Projection w z f R} {K : Set ℝ} {u : ℝ → Plane}

def interval (T : ℝ) (n i : ℕ) := Icc (i*(T/n)) ((i+1:ℕ)*(T/n))

def followsSet (w : Wall L U) (f : Frame L) (Ω : Set Plane) (R h M : ℝ)
    (x : Plane) (T ε κ : ℝ) (n i : ℕ) (u : ℝ → Plane) :=
  {p | p ∈ Ω ∧ dist p x ≤ M*h ∧ AtLevel w f R h p
    {y | κ/4 < y.2 ∧ ∀ t ∈ interval T n i, dist y (u t) < ε}}

/-- The same list is repeated exactly n times. During each execution,
all physical legs stay in the fluid with positive scaled clearance and
within the prescribed error of all target points in the clock interval. -/
def Tracks (A : List (Action w f Ω)) (R h M : ℝ) (x : Plane)
    (T ε κ : ℝ) (n : ℕ) (u : ℝ → Plane) : Prop :=
  steps A x n ∈ Ω ∧ dist (steps A x n) x ≤ M*h ∧
  AtLevel w f R h (steps A x n) {y | dist y (u T) < ε} ∧
  ∀ i < n, Walk 1 (followsSet w f Ω R h M x T ε κ n i u)
    A (steps A x i) (steps A x (i+1))

theorem transfer (b : Band f Ω E δ R) (hh : 0 < h) (hN : 0 ≤ N) (hκ : 0 < κ)
    (hn : 0 < n) (ha : Ready P h N a W) (hk : w.Matches z K)
    (he : Exact P Ω K h (budget N (W.length*n) 0))
    (hm : budget N (W.length*n) 0 * h < min (ε/2) (κ/4)) (hs : w.q s ∈ K)
    (hd : d ∈ Ioc 0 (R/8)) (m : Room P Ω h (f.chart s d) (κ/2) (budget N (W.length*n) 0))
    (hu : u 0 = w.location h s d) (ht : TracksPath (w.frozen s) W T (ε/2) κ n u) :
    Tracks (W.map a) R h (budget N (W.length*n) 0) (f.chart s d) T ε κ n u := by
  let x := f.chart s d
  let C := budget N (W.length*n) 0
  let S := fun i => {y : Plane | κ/2 < y.2 ∧ ∀ t ∈ interval T n i, dist y (u t) < ε/2}
  obtain ⟨_,_,hb,hx⟩ := incident P b hk hs hd h
  obtain ⟨y,hy,hT,hr⟩ := ht
  have hl : Close P h x 0 x (y 0) := by rw [hy,hu];exact hx
  have hg (i : ℕ) (hi : i < n) : Route (P.B x) (S i) W (y i) (y (i+1)) := by
    rw [show P.B x = w.frozen s from hb]
    exact hr i hi
  obtain ⟨hc,hf⟩ := repeat_track b hh hN (half_pos hκ) ha m hl
    (fun i _ v hv => hv.1.le) hg
  obtain ⟨i,hi,hi'⟩ := endpoint_mem hn hf
  have ht₁ := hc n le_rfl
  have ht₂ := (lt_min_iff.mp hm).1
  have ht₃ := (lt_min_iff.mp hm).2
  have hd₁ {p q v : Plane} (h₁ : Close P h x C p q) (h₂ : dist q v < ε/2) :
      dist (P.scaled h p) v < ε :=
    (dist_triangle _ q _).trans_lt (by linarith [h₁.scaled.trans_lt ht₂])
  refine ⟨hi'.1.1,ht₁.physical,he s hs d hd _ hi'.1 ht₁.physical _ (hd₁ ht₁ hT),?_⟩
  intro i hi
  apply (hf i hi).mono
  rintro p ⟨hp,v,hv,hq⟩
  refine ⟨hp.1,hq.physical,he s hs d hd p hp hq.physical _ ⟨?_,fun t ht => hd₁ hq (hv.2 t ht)⟩⟩
  have h₀ := hq.scaled.trans_lt ht₃
  rw [Prod.dist_eq,max_lt_iff] at h₀
  have h₁ := h₀.2
  rw [Real.dist_eq,abs_lt] at h₁
  linarith [h₁.1,hv.1]

end SingleControl.CollarWave
