module

public import SingleControl.CollarBranchExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Forward propagation and literal backward tracing from perturbed starts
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

variable {x₀ x y v : Plane} {w : Wall L U} {z : Scale L} {P : Projection w z f R}
  {K₀ C M κ : ℝ} {W : List (Leg U)} {A : Leg U → Action w f Ω}
  {S : Set Plane} {i : Inlet.Fibre p t}

/-- In the inverse test the model signs are reversed, while the physical
program is traced back through the very same positive-time commands. -/
def modelOrder (rev : Bool) (W : List (Leg U)) : List (Leg U) :=
  if rev then PacketCut.inverse W else W

def physicalOrder (rev : Bool) (A : List (Action w f Ω)) : List (Action w f Ω) :=
  if rev then A.reverse else A

def orientation (rev : Bool) : ℝ := if rev then -1 else 1

theorem orientation_trace (b : Band f Ω E δ R) (hh : 0 < h) (hK : 0 ≤ K₀) (hC : 0 ≤ C)
    (hκ : 0 < κ) (hs : ∀ y ∈ S, κ ≤ y.2) (ha : Ready P h K₀ A W)
    (m : Room P Ω h x₀ κ (budget K₀ W.length C)) (rev : Bool)
    (route : Route (P.B x₀) S (modelOrder rev W) y v) (hx : Close P h x₀ C x y) :
    ∃ x', Walk (orientation rev) (shadow P Ω h x₀ (budget K₀ W.length C) S)
      (physicalOrder rev (W.map A)) x x' ∧ Close P h x₀ (budget K₀ W.length C) x' v := by
  cases rev
  · exact (both_directions b hh hK hC hκ hs ha m route).1 hx
  have he := PacketCut.reverse_route route
  rw [modelOrder,ite_eq_left rfl,PacketCut.inverse_inverse] at he
  exact (both_directions b hh hK hC hκ hs ha m he).2 hx

def tubeSet (B : Inlet.Band p t) (U : Set ℝ) (i : Inlet.Fibre p t)
    (Ω : Set Plane) (R h M : ℝ) (x₀ : Plane) (S : Set Plane) : Set Plane :=
  {q | q ∈ Ω ∧ dist q x₀ ≤ M*h ∧ OnBranch B U i R h q
    {z | ∃ v ∈ S, dist z v ≤ M*h}}

/-- The frozen height u is not required to equal the incident level of
the current point x. The latter can already have undergone a cut or probe. -/
def Comparison (B : Inlet.Band p t) (K : Set ℝ) (R h C M κ : ℝ)
    (W : List (Leg U)) (A : List (Action w f Ω)) :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ rev S, (∀ y ∈ S, κ ≤ y.2) → ∀ v, Route (B.W i u,u) S (modelOrder rev W) y v →
  ∃ x', Walk (orientation rev) (tubeSet B U i Ω R h M (site B i u d) S)
    (physicalOrder rev A) x x' ∧ OnBranch B U i R h x' {z | dist z v ≤ M*h}

theorem compare_of_ready (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hk : K ⊆ U) (P : Projection (a.standard B ho hs) z f R)
    (hz : (a.standard B ho hs).Matches z K)
    (hh : 0 < h) (hC : 0 ≤ C) (hK : 0 ≤ K₀) (hκ : 0 < κ)
    {A : Leg U → Action (a.standard B ho hs) f Ω} (ha : Ready P h K₀ A W)
    (he : Exact P Ω K h (budget K₀ W.length C))
    (hr : Retained (a.standard B ho hs) f B K R h (budget K₀ W.length C))
    (hm : ∀ x ∈ Ω, x ∈ inner f (R/8) → Room P Ω h x κ (budget K₀ W.length C)) :
    Comparison B K R h C (budget K₀ W.length C) κ W (W.map A) := by
  intro i u hu d hd x hx y hy rev S hS v route
  have h₀ := a.speed B ho hs i (hk hu)
  have hw := a.weight B ho hs i (hk hu)
  obtain ⟨h₁,h₂,h₃,_⟩ := incident P b hz (h₀.symm ▸ hu) hd h
  rw [a.site B i (hs (hk hu))] at h₁ h₂ h₃
  rw [Wall.frozen,hw,h₀] at h₃
  have h₄ {y : Plane} (T : Set Plane) := exact_branch (x := y) (S := T) a b ho hs hk P he hr (i := i) hu hd
  have h₅ : Close P h (site B i u d) C x y := by
    have hq : P.scaled h x = y := (h₄ {y} (hy.region a b hs)
      (hx.trans (mul_le_mul_of_nonneg_right (le_budget hK _ _) hh.le))).mp hy
    exact ⟨hx,by rw [hq,dist_self]; positivity⟩
  rw [← h₃] at route
  obtain ⟨x',hwalk,hclose⟩ := orientation_trace b hh hK hC hκ hS ha (hm _ h₁ h₂) rev route h₅
  refine ⟨x',hwalk.mono ?_,(h₄ _ hwalk.ends.2.1 hclose.physical).mpr hclose.scaled⟩
  rintro q ⟨h₆,p,hp,hq⟩
  exact ⟨h₆.1,hq.physical,(h₄ _ h₆ hq.physical).mpr ⟨p,hp,hq.scaled⟩⟩

end SingleControl.CollarWave
