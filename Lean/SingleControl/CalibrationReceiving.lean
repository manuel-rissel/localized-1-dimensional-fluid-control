module
public import SingleControl.CalibrationWallLoad
public import SingleControl.ConeFrameEffective
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Passing the incoming packets to the full-wall load -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}

open Planar.ArcControl
variable {L δ : ℝ} {E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ}
  {y : Cone.Rough.BoundaryData c}
variable {I : ℕ → Type} [∀ n, Fintype (I n)] {p : ∀ n, I n → Slot}
  {Δ h : ℕ → ℝ} {F : ℕ → Load (interior A) T} {D' : ℕ → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  (g : ∀ n, Cut dom T (Δ n) γ (h n) β C (p n) l (F n) (D' n))

theorem receiving {r : Lp ℝ 2 (time T)} {d : Signals c T}
    (tube : Tube f A E δ)
    (e : Wall L) (b₀ : ℝ → ℝ) (hr : ⇑r =ᵐ[time T] (Ioc a b).indicator b₀)
    (hg : ⇑d =ᵐ[time T] (Ioc a b).indicator (fun t => b₀ t • y)) (ha : 0 ≤ a)
    (hi : ∀ v τ, Tendsto (fun i => fresh dom (p i) (g i).incoming τ v) atTop
      (𝓝 (∫ t in Ioc a b ∩ Iic τ, b₀ t *
        (functional dom y v + wallLoad tube dom e v)))) :
    Receiving g (targetLoad dom d + errorLoad tube dom e r) := by
  intro t ht z
  rw [integral_window ha ht _ _ _ (target_rate tube dom e b₀ hr hg z)]
  exact hi _ _

theorem frozen_receiving {r : Lp ℝ 2 (time T)} {d : Signals c T}
    (tube : Tube f A E δ) (e : Wall L) (b₀ : ℝ → ℝ)
    (hr : ⇑r =ᵐ[time T] (Ioc a b).indicator b₀)
    (hg : ⇑d =ᵐ[time T] (Ioc a b).indicator (fun t => b₀ t • y)) (ha : 0 ≤ a)
    {z : ℕ → Scalar (interior A)} {b' : ℕ → ℝ → ℝ}
    (hpack : ∀ i j, (g i).incoming j = b' i ((p i j).stop) • z i)
    (hi : ∀ v τ, Tendsto (fun i => ∑ j, if (p i j).stop ≤ τ then
        ⟪recover dom (b' i ((p i j).stop) • z i),recover dom v⟫_ℝ else 0) atTop
      (𝓝 (∫ t in Ioc a b ∩ Iic τ, b₀ t *
        (functional dom y v + wallLoad tube dom e v)))) :
    Receiving g (targetLoad dom d + errorLoad tube dom e r) := by
  refine receiving g tube e b₀ hr hg ha ?_
  intro v τ
  simp only [fresh,hpack]
  exact hi _ _

end SingleControl.Calibration
