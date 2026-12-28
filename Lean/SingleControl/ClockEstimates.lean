module
public import SingleControl.ClockBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # A common energy and variation bound for all the selected cuts -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

open SingleControl.Signed (driftTrain wallTrain gamma gamma_smooth gamma_supported)
variable {d M : ℝ} {w : ℝ → ℝ} {am : Fin n → ℝ} {q : Pulse.Slot}
open Planar.ArcControl SingleControl.JointWall
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ : ℝ → ℝ} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {g₀ g₁ g' : Signals c T} {L : Type} [TopologicalSpace L]
  {D : K → ℝ → ℝ}

open SingleControl.Calibration
open SingleControl.Mesh (Matches PriorValues)
variable {E Γ' : Set Plane} {dom : Domain (interior E) Γ'}
  {l : VelocityInterpolation (interior E) R}
  {C C₁ C₂ X₀ R₁ R₂ H₀ Δ : ℝ}
  {B : Cone.Rough.V (interior E) T →L[ℝ] Load (interior E) T}
  {F : Load (interior E) T}

structure Estimates (dom : Domain (interior E) Γ') (l : VelocityInterpolation (interior E) R)
    (T γ κ C C₁ C₂ X₀ R₁ R₂ h : ℝ) : Prop where
  le : C ≤ C₁
  small : C₁*h ≤ 1
  control : ∀ {n : ℕ} {σ : Fin n → Pulse.Slot} {Δ : ℝ}
    {B : Cone.Rough.V (interior E) T →L[ℝ] Load (interior E) T}
    {F : Load (interior E) T} (q : Cut dom T Δ γ h κ C σ l F B), q.Control C₁
  energy : ∀ {n : ℕ} {σ : Fin n → Pulse.Slot} {Δ : ℝ}
    {B : Cone.Rough.V (interior E) T →L[ℝ] Load (interior E) T}
    {F : Load (interior E) T} (q : Cut dom T Δ γ h κ C σ l F B),
    Bounded B C₂ → ‖q.U 0‖ ≤ X₀ → ‖F‖ ≤ X₀ →
    (Cut.grid (control q) le small).Controlled R₁ R₂

theorem estimates (dom : Domain (interior E) Γ') (l : VelocityInterpolation (interior E) R)
    (hT : 0 ≤ T) (hγ : 0 < γ) (hk : 0 ≤ κ) (hc : 0 ≤ C) (hb : 0 ≤ C₂) (X₀ : ℝ) :
    ∃ C₁ R₁ R₂, 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      Estimates dom l T γ κ C C₁ C₂ X₀ R₁ R₂ h := by
  obtain ⟨D,hd,hc'⟩ := all_controlled dom hc
  obtain ⟨L,hl,N,hn,hu⟩ := Grid.uniform dom hT hγ hk (hc.trans hd) hb X₀ R
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, D*h < 1 :=
    (show Tendsto (fun h : ℝ => D*h) (𝓝[>] 0) (𝓝 (D*0)) from
      (continuous_const.mul continuous_id).continuousWithinAt).eventually
      (gt_mem_nhds (by simp))
  refine ⟨D,L,N,hl,hn,?_⟩
  filter_upwards [hs,hu] with h hh hh'
  refine ⟨hd,hh.le,fun q => hc' q,?_⟩
  intro n σ Δ B F q ht hi hf
  apply hh' (B := B) (F := F) _ ht _ hf
  change ‖Calibration.without dom σ q.Q q.U 0‖ ≤ X₀
  rwa [Calibration.without_zero q.packed]

end SingleControl.Clock
