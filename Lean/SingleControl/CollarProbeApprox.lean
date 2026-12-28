module

public import SingleControl.CollarProbeFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Error addition for a finite sequence of probe translations
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

def vectors (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t) (u : ℝ)
    (b : Coeff I) : List Plane :=
  b.map fun m => (-m.2) • B.probe i (V dom p m.1) u

theorem partial_head (v : Plane) (L : List Plane) (hs : s ∈ Icc (0:ℝ) 1) :
    PacketCut.Partial (v :: L) (s • v) :=
  Or.inr ⟨[],v,L,s,rfl,hs,by simp⟩

theorem partial_cons (v : Plane) {L : List Plane} (h : PacketCut.Partial L y) :
    PacketCut.Partial (v :: L) (v + y) := by
  rcases h with h | ⟨a,b,c,r,rfl,hr,rfl⟩
  · exact Or.inl (by simp [h])
  exact Or.inr ⟨v :: a,b,c,r,rfl,hr,by simp [add_assoc]⟩

def nearPath (P : Projection w z f R) (h T ε : ℝ) (y : Plane) (L : List Plane) : Set Plane :=
  {x | ∃ v, PacketCut.Partial L v ∧ dist (P.scaled h x) (y + T • v) ≤ ε}

def ProbeFollows (dom : Domain Ω Γ) (p : Densities c) (P : Projection w z f R)
    (h T ε : ℝ) (x : Plane) (b : Coeff I) (L : List Plane) :=
  traces dom p h (nearPath P h T ε (P.scaled h x) L) (times T b) x ∧
    dist (P.scaled h (walk dom p h (times T b) x)) (P.scaled h x + T • L.sum) ≤ ε

theorem follows_cons {P : Projection w z f R} {k : Probe I} {v : Plane} {L' : List Plane}
    (he : 0 < ε)
    (h₁ : ∀ s ∈ Icc (0:ℝ) 1,
      dist (P.scaled h (shortPath (probeFlow dom p k) (r*T) h x s))
        (P.scaled h x + T • (s • v)) ≤ ε/2)
    (h₂ : ProbeFollows dom p P h T (ε/2) ((Signed.motion dom p k).Φ (r*T*h) x) b L') :
    ProbeFollows dom p P h T ε x ((k,r) :: b) (v :: L') := by
  let x' := (Signed.motion dom p k).Φ (r*T*h) x
  have hd : dist (P.scaled h x') (P.scaled h x + T • v) ≤ ε/2 := by
    have h := h₁ _ (right_mem_Icc.mpr zero_le_one)
    rw [short_end,one_smul] at h
    exact h
  have hi (y u : Plane) (hy : dist y (P.scaled h x' + T • u) ≤ ε/2) :
      dist y (P.scaled h x + T • (v+u)) ≤ ε := by
    rw [smul_add,← add_assoc]
    have hh := dist_triangle y (P.scaled h x' + T • u) (P.scaled h x + T • v + T • u)
    rw [dist_add_right] at hh
    linarith
  refine ⟨⟨?_,traces_mono h₂.1 ?_⟩,?_⟩
  · exact fun s hs => ⟨_,partial_head v L' hs,(h₁ s hs).trans (half_le_self he.le)⟩
  · rintro q ⟨w,hw,hq⟩
    exact ⟨v+w,partial_cons _ hw,hi _ _ hq⟩
  · rw [List.sum_cons]
    exact hi _ _ h₂.2

theorem follows_nil (dom : Domain Ω Γ) (p : Densities c) (P : Projection w z f R)
    (h T : ℝ) (he : 0 < ε) (x : Plane) : ProbeFollows dom p P h T ε x ([] : Coeff I) [] := by
  refine ⟨?_,?_⟩
  · exact ⟨0,PacketCut.partial_zero [],by simpa using he.le⟩
  simp [walk,times,Signed.walk,he.le]

end SingleControl.CollarWave
