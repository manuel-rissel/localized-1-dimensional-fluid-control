module
public import SingleControl.CalibrationAttempt
public import SingleControl.SignedGridSequence
public import SingleControl.ClockProgram
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The finite clocked experiments for the compact grid -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open Planar.ArcControl


open Signed CollarWave Cone.Passive Separate MeasureTheory
open SingleControl.WavePacket SingleControl.WavePacket.Word

def Clocked : Prop :=
  ∀ {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c}
    {L δ R t u τ : ℝ} {f : Frame L} {B₀ : Inlet.Band p t}
    {I U : Set ℝ} {F : Finset (Probe I)}
    {q : Window B₀ U u} {e : Persistent dom B₀ F U} {j : Inlet.Fibre p t}
    {ψ : ℝ → ℝ} {tube : Tube f A E δ} {v₀ : Setup f c p p.u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {b : ℝ → ℝ} {prep : Preparation b}
    {m : Cut.OutwardLift p v₀.Y₀} {K : Set ℝ} {α : ℝ} {b₀ : ↥F → ℝ}
    {M N gain lo hi B J O : ℝ},
    GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O →
    ∀ {S η ε H : ℝ} (l : VelocityInterpolation (interior A) H),
    0 < S → 0 < η → 0 < ε →
    ∀ {K₀ P : Type} [TopologicalSpace K₀] [CompactSpace K₀] [T2Space K₀]
      [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (X : C(K₀,Solenoidal (interior A))) (drive : C(K₀,Reset.Drive (interior A) S))
      (A₀ D : P → ℝ → ℝ) {I₀ J₀ : Set ℝ} {a₀ a₁ s : ℝ},
    Cone.Background S S I₀ A₀ → Cone.Background S S J₀ D →
    Continuous (fun x : P × ℝ => D x.1 x.2) → 1 ≤ O →
    (∀ y, ∀ t ∈ Icc 0 S, |D y t| ≤ O) →
    0 < a₀ → a₀ < a₁ → a₁ < s → s < S →
    I₀ ∪ J₀ ⊆ Ioo a₀ a₁ →
    ∀ {W G : List (Leg q.levels)} {T D₀ : ℝ},
    0 < T → 0 ≤ D₀ → 2 * Clock.netCost a₀ a₁ ((α+1)*T*gain) (T^6*gain) b < η/2 →
    ∀ (U₀ : P → Lp ℝ 2 (time S)),
    (∀ k, ⇑(U₀ k) =ᵐ[time S] A₀ k +
      Clock.netCost a₀ a₁ ((α+1)*T*gain) (T^6*gain) b • Clock.refund a₀) →
    ∃ (κ C₀ C₁ C₂ R₁ R₂ : ℝ) (err : ℝ → ℝ), 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ Tendsto err (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = a₁-a₀ →
      ∀ g : GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D₀ h,
      ∃ σ : Fin n → Slot, Clock.Timing S a₀ a₁ h ((T^6*gain)*h) σ ∧
        Nonempty (Attempt dom l s (1/4) κ C₀ C₁ C₂ R₁ R₂ h (-(T^6*gain)*Pulse.mass b) σ X drive
          v₀.q v₀.Y₀ p.u A₀ D U₀ g.Q g.packet η ε (err h))
end SingleControl.Calibration
