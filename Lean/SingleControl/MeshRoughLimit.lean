module
public import SingleControl.MeshRoughMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong left limits for rough initial velocities -/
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
variable {A₀ A₁ : ℝ → ℝ} {ζ₀ ζ₁ : Plane → ℝ}

theorem Before.rough_limit (b : Before dom Y 0 x f α g Q (ends σ) r U i)
    (hs : History.Started Finset.univ (begins σ) (ends σ) γ h T)
    (hm : StrictMono (ends σ)) (hY : ProfileLift p Y) (hc : Continuous α)
    (hfirst : 0 < origin (σ i) (γ*h))
    (ha : ContDiff ℝ ∞ A₀) (hb : ContDiff ℝ ∞ A₁)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁)
    (ho : OnWall c ζ₀) (hu : OnWall c ζ₁)
    (hg : OnPair c g σ i (γ*h) ζ₀ ζ₁ A₀ A₁)
    (hp : Pulse.Packed T Δ σ) (hc' : ContinuousOn (D₁ i) (Flux.times (σ i).stop (σ i).r)) :
    Tendsto (remainder σ D₁ (vorticity Ω U)) (𝓝[<] (σ i).stop)
      (𝓝 (r i - D₁ i (σ i).stop)) := by
  apply left_remainder hp _ hc'
  obtain ⟨s,z',W,G,P,hs',hW,he,hU⟩ := b.rough_motion hs hm hY hc hfirst ha hb h₀ h₁ ho hu hg
  have hlt : s < (σ i).stop :=
    hs'.room.trans_lt ((sub_le_self _ (mul_pos hs.gap hs.step).le).trans_lt
      (sub_lt_self _ (pow_pos (σ i).pos 2)))
  rw [← he]
  exact left_value hlt hW.continuous hU

end SingleControl.Mesh
