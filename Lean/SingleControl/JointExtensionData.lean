module
public import SingleControl.Reflection

/-! # Simultaneous availability at unit viscosity -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}


/-- Approximation of the entire finite list, on compact parameter families,
at viscosity one and arbitrary time horizon. -/
def UnitAvailableList (dom : Domain Ω Γ) (c : Arcs Ω Γ) (Y : H Ω) (φ : ℝ → ℝ)
    {n : ℕ} (P : Fin n → ℝ → ℝ) : Prop :=
  ∀ T η ε : ℝ, 0 < T → 0 < η → 0 < ε →
  ∀ (K L : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L],
  ∀ (X₀ : C(K,Solenoidal Ω)) (f : C(K,Reset.Drive Ω T))
    (A : L → ℝ → ℝ) (D : Fin n → L → ℝ → ℝ),
    (∃ I, Cone.Background T T I A) → (∀ i, ∃ J, Cone.Background T T J (D i)) →
    ∃ B : L → ℝ → ℝ, (∃ J, Cone.Background T T J B) ∧
      (∀ i, Pulse.primitive (B i) T = Pulse.primitive (A i) T) ∧
      (∀ i t, |Pulse.primitive (B i) t - Pulse.primitive (A i) t| < η) ∧
      ∀ k i, ∃ (g h : Signals c T) (u v : X Ω),
        JointTrace c φ (B i) g ∧
        (∀ᵐ t ∂time T, ⇑(h t) =ᵐ[Cone.Inlet.ds c]
          fun r => A i t * φ r + ∑ j, D j i t * P j r) ∧
        Terminal dom Y 1 T (X₀ k) (f k) (B i) g u ∧
        Terminal dom Y 1 T (X₀ k) (f k) (A i) h v ∧ ‖u - v‖ < ε

end SingleControl.Reflection
