module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Stream
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Control by a pair of boundary profiles

The control arc, its chart and the profiles are fixed before the data.
The predicates in this file contain no assumptions on transport or on
the existence of solutions. The conditional result is in Boundary.Main.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set MeasureTheory Filter Spatial
open scoped Topology

/-- A smooth bounded simply connected domain and a relatively open control set. -/
structure Domain (Ω Γ : Set Plane) : Prop where
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty
  simplyConnected : SimplyConnectedSpace Ω
  smooth : ∀ z ∈ frontier Ω, ∃ ρ : Plane → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ρ ∧ ρ z = 0 ∧ gradient ρ z ≠ 0 ∧
    ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0
  arc : ∃ U : Set Plane, IsOpen U ∧ Γ = U ∩ frontier Ω
  accessible : Γ.Nonempty

structure Control (T Δ : ℝ) (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) α
  compact : HasCompactSupport α
  support : tsupport α ⊆ Ioo (T-Δ) T

variable {Ω Γ : Set Plane} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual endpoints of the momentum and trace equations. The same
prescribed force acts up to the terminal time, also off the control support. -/
def Reachable (c : Chart Ω Γ) (ν T Δ : ℝ) (u₀ : H Ω) (F : ℝ → H Ω) : Set (X Ω) :=
  {y | ∃ α β : ℝ → ℝ, Control T Δ α ∧ Control T Δ β ∧
    Endpoint c ν T u₀ F α β (val Ω y)}

def Target (c : Chart Ω Γ) (ν T Δ : ℝ) (u₀ : H Ω) (F : ℝ → H Ω)
    (P : X Ω →L[ℝ] E) : Prop :=
  ∀ v : X Ω, ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ Reachable c ν T Δ u₀ F, ‖y - v‖ < ε ∧ P y = P v

/-- Boundary controllability with the two explicit profiles determined by
the chart. The proof is in Boundary.Advance. -/
def PairedBoundaryControl : Prop :=
  ∀ Ω Γ : Set Plane, Domain Ω Γ → ∃ c : Chart Ω Γ, c.Uniform ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T →
    ∀ u₀ ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ Δ : ℝ, 0 < Δ → Δ < T →
    ∀ k : ℕ, ∀ P : X Ω →L[ℝ] EuclideanSpace ℝ (Fin k), Target c ν T Δ u₀ F P

end LocalizedBoundary
