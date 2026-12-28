module
public import SingleControl.Theorems.JointLimitRead
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Compact parameter families of measured trajectories for a common clock -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace


open Planar.ArcControl

variable {A Γ E : Set Plane} {L K δ s T a b μ C H₀ : ℝ} {f : Frame L} {c : Arcs (interior A) Γ}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {B D : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
  {e : Wall L} {y z : Cone.Rough.BoundaryData c}
  {u r : Lp ℝ 2 (time T)} {Y : H (interior A)} {α β : ℝ → ℝ}
  {M N : Scalar (interior A) →L[ℝ] H (interior A)}

variable {K₀ P : Type} [TopologicalSpace K₀] [TopologicalSpace P]
  {X : C(K₀,Solenoidal (interior A))} {J : C(K₀,Reset.Drive (interior A) T)}
  {α₀ : P → ℝ → ℝ} {φ ψ : ℝ → ℝ} {η ε : ℝ}
  {G : C(P,Signals c T)} {Z : C(K₀ × P,Scalar (interior A))}
  {U R : P → Lp ℝ 2 (time T)}
  {h γ κ C₀ C₁ C₂ R₁ R₂ err : ℝ} {m : ℕ} {p : Fin m → Slot}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)} {v : Scalar (interior A)}

structure SlotAttempt (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K)
    (s γ κ C₀ C₁ C₂ R₁ R₂ h μ : ℝ) (p : Fin m → Slot)
    (X : C(K₀,Solenoidal (interior A))) (J : C(K₀,Reset.Drive (interior A) T))
    (y : Cone.Rough.BoundaryData c) (Y : H (interior A)) (φ : ℝ → ℝ)
    (α₀ : P → ℝ → ℝ) (U : P → Lp ℝ 2 (time T))
    (Q : Scalar (interior A) →L[ℝ] Scalar (interior A))
    (packets : P → Fin m → Scalar (interior A)) (η ε err : ℝ) where
  Z : K₀ × P → Scalar (interior A)
  trial : Trial dom c Y φ X J α₀ Z η (ε/3)
  amplitude : K₀ × P → Lp ℝ 2 (time T)
  close : ∀ u, ‖amplitude u - U u.2‖ ≤ err
  actual : K₀ × P → ℝ → ℝ
  drift : K₀ × P → Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T
  reading : ∀ u : K₀ × P, SlotMeasured dom l s γ κ C₀ C₁ C₂ R₁ R₂ h μ p
    (X u.1) (J u.1) y Y (amplitude u) (actual u) (drift u) Q (packets u.2) (Z u)

end SingleControl.Calibration
