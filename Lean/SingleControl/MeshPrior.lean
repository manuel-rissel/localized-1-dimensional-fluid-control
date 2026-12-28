module
public import SingleControl.MeshLocalCurl
public import SingleControl.PulseSlotIsolated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Previous endpoints and separation of the physical slots -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

open SingleControl.Pulse.Cartesian.SlotEnergy
variable {r : Fin n → Scalar Ω} {i : Fin n}
  {σ : Fin n → Pulse.Slot} {γ h Δ : ℝ} {D₁ : Fin n → ℝ → Scalar Ω}

/-- All preceding slots are over, and every later one has yet to start.
The free gap before the current pulse lies inside this interval. -/
structure Prior (σ : Fin n → Pulse.Slot) (i : Fin n) (s g : ℝ) : Prop where
  nonneg : 0 ≤ s
  room : s ≤ origin (σ i) g
  before : ∀ j, j < i → (σ j).stop ≤ s
  after : ∀ j, i < j → (σ i).stop ≤ (σ j).stop-(σ j).r^2

theorem spacing (hs : History.Started Finset.univ (begins σ) (ends σ) γ h T)
    (hm : StrictMono (ends σ)) {j : Fin n} (hj : j < i) :
    (σ j).stop ≤ origin (σ i) (γ*h) := by
  rcases hs.separate j (Finset.mem_univ _) i (Finset.mem_univ _) hj.ne with h'|h'
  · exact le_sub_iff_add_le.mpr h'
  have h₁ := hm hj
  have h₂ := mul_pos hs.gap hs.step
  unfold ends at h₁ h'
  unfold begins at h'
  linarith [sq_nonneg (σ j).r]

theorem Before.prior (b : Before dom Y 0 (recover dom z) f α g Q (ends σ) r U i)
    (hs : History.Started Finset.univ (begins σ) (ends σ) γ h T)
    (hm : StrictMono (ends σ)) :
    ∃ s z' W, Prior σ i s (γ*h) ∧ s < (σ i).stop ∧
      LocalPath dom Y s (σ i).stop (recover dom z') f α g W ∧
      W (σ i).stop = (recover dom (r i)).val ∧ EqOn U W (Ico s (σ i).stop) := by
  obtain ⟨_,s,x',hn,hl,hj,hx,_,W,_,hw,he,hp⟩ := b
  have hb : ∀ j, i < j → (σ i).stop ≤ (σ j).stop-(σ j).r^2 := by
    intro j hj'
    exact (spacing hs hm hj').trans (sub_le_self _ (mul_pos hs.gap hs.step).le)
  rcases hx with ⟨rfl,rfl⟩|⟨j,hj',rfl,rfl⟩
  · exact ⟨_,z,W,⟨hn,hs.first i (Finset.mem_univ _),hj,hb⟩,hl,hp,hw,he⟩
  exact ⟨_,Q (r j),W,⟨hn,spacing hs hm hj',hj,hb⟩,hl,hp,hw,he⟩

end SingleControl.Mesh
