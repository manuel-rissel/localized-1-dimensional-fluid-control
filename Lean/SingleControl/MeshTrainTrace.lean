module
public import SingleControl.MeshSignedSum
public import SingleControl.MeshLoadTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering the wall load of the entire passive train -/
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
variable {g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ : Fin n → ℝ → ℝ} {L₁ : Fin n → ℝ → H Ω}

open SingleControl.Cone.Passive (pairing)

theorem train_trace (hp : Pulse.Packed T Δ σ) (hb : InSlots σ b₁)
    (ht : ∀ i, ∀ t ∈ Flux.times (σ i).stop (σ i).r,
      TracePair (D₁ i t) (L₁ i t) (b₁ i t • pairing dom q₁)) :
    ∀ᵐ t ∂time T, TracePair (active σ D₁ t) (pulseField σ L₁ t)
      (total b₁ t • pairing dom q₁) := by
  filter_upwards [open_windows σ T] with t he
  by_cases hw : ∃ i, t ∈ (σ i).window
  · obtain ⟨i,hi⟩ := hw
    rw [active_during hp hi,field_inside hp hi he,hb.in_window hp hi]
    exact ht i t ((he i).mpr hi)
  push Not at hw
  rw [active_off hw,field_outside hw he,hb.off hw]
  intro w
  simp

theorem train_load (hp : Pulse.Packed T Δ σ) (hb : InSlots σ b₁)
    (ht : ∀ i, ∀ t ∈ Flux.times (σ i).stop (σ i).r,
      TracePair (D₁ i t) (L₁ i t) (b₁ i t • pairing dom q₁))
    (hg : ∀ᵐ t ∂time T, g t = g₀ t + total b₁ t • q₁) (f : Drive Ω T) :
    ∀ᵐ t ∂time T, TracePair (active σ D₁ t) (pulseField σ L₁ t)
      (fun w => wallLoad dom 1 f g t w - wallLoad dom 1 f g₀ t w) := by
  filter_upwards [train_trace hp hb ht,wall_difference dom f hg] with t ha he
  exact fun w => (ha w).trans (he w).symm

end SingleControl.Mesh
