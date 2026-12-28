module
public import SingleControl.MeshStrongStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A strong local restart strictly before every gap -/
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

theorem Before.rough_prior (b : Before dom Y 0 x f α g Q (ends σ) r U i)
    (hs : History.Started Finset.univ (begins σ) (ends σ) γ h T)
    (hm : StrictMono (ends σ)) (hY : ProfileLift p Y) (hc : Continuous α)
    (hfirst : 0 < origin (σ i) (γ*h)) :
    ∃ s z' W, Prior σ i s (γ*h) ∧ s < (σ i).stop ∧
      LocalPath dom Y s (σ i).stop (recover dom z') f α g W ∧
      W (σ i).stop = (recover dom (r i)).val ∧ EqOn U W (Ico s (σ i).stop) := by
  obtain ⟨_,s,x',hn,hl,hj,hx,_,W,_,hw,he,hp⟩ := b
  have hb : ∀ j, i < j → (σ i).stop ≤ (σ j).stop-(σ j).r^2 := by
    intro j hj'
    exact (spacing hs hm hj').trans (sub_le_self _ (mul_pos hs.gap hs.step).le)
  rcases hx with ⟨rfl,rfl⟩|⟨j,hj',rfl,rfl⟩
  · have hroom : origin (σ i) (γ*h) < (σ i).stop :=
      (sub_le_self _ (mul_pos hs.gap hs.step).le).trans_lt
        (sub_lt_self _ (pow_pos (σ i).pos 2))
    obtain ⟨s,hs',z',h'⟩ := hp.strong_start hY hc hfirst hroom.le
    exact ⟨s,z',W,⟨hs'.1.le,hs'.2.le,fun j hj' => (hj j hj').trans hs'.1.le,hb⟩,
      hs'.2.trans hroom,h',hw,he.mono (Ico_subset_Ico_left hs'.1.le)⟩
  exact ⟨_,Q (r j),W,⟨hn,spacing hs hm hj',hj,hb⟩,hl,hp,hw,he⟩

end SingleControl.Mesh
