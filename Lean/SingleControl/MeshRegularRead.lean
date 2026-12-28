module
public import SingleControl.MeshRegularSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform sampling and endpoint recovery from physical data -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Passive (pairing)
open SingleControl.Calibration (signedDrift)
variable {E Γ : Set Plane} {dom : Domain (interior E) Γ}
  {c : Arcs (interior E) Γ} {p : Densities c} {Y : H (interior E)}
  {Q : Scalar (interior E) →L[ℝ] Scalar (interior E)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {T Δ γ h C κ R : ℝ}
  {α A₀ : ℝ → ℝ} {g g₀ : Signals c T} {q₀ q₁ : Cone.Rough.BoundaryData c}
  {b₁ b₂ : Fin n → ℝ → ℝ}
  {D₁ : Fin n → ℝ → Scalar (interior E)} {L₁ : Fin n → ℝ → H (interior E)}
  {f : Drive (interior E) T} {x : Solenoidal (interior E)}
  {q : Scalar (interior E)} {l : VelocityInterpolation (interior E) R}
  {r : Fin n → Scalar (interior E)} {U : ℝ → H (interior E)}
  {u : ℝ → X (interior E)} {S : Fin n → ℝ}
  {M N : ℝ → Scalar (interior E) →L[ℝ] H (interior E)}
  {P : V (interior E) T →L[ℝ] Load (interior E) T}

open Planar.WallData (read)
variable {ζ₀ ζ₁ : Plane → ℝ} {A B X : ℝ}
  {h₀ : ContDiff ℝ ∞ ζ₀} {h₁ : ContDiff ℝ ∞ ζ₁}
variable {m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁}
  (op : PassageBounds dom Q σ D₁ h C)
  (a : Regular m q₀ h₀ h₁ A B X)

open SingleControl.Pulse.Cartesian.LocalPath (ResidualCost Fits sampleFactor fits_small)

def Fine (dom : Domain (interior E) Γ) (γ B C h : ℝ) : Prop :=
  ∃ D, ResidualCost dom C C D ∧ Fits γ B D C h

theorem fine_small (dom : Domain (interior E) Γ) (γ B : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Fine dom γ B C h := by
  obtain ⟨D,_,hd⟩ := Flux.nonlinear dom C C hc hc
  filter_upwards [fits_small γ B D C] with h hh
  exact ⟨D,hd,hh⟩

def allowance (dom : Domain (interior E) Γ) (h₀ : ContDiff ℝ ∞ ζ₀)
    (Y : H (interior E)) (A B C T X : ℝ) :=
  Energy.budget dom (read dom h₀.continuous) Y (read dom (smooth_gradient h₀).continuous) A B C T X

include a op in
theorem Regular.read
    (hr : ReadsKicked dom Y x f α g (ends σ) Q q)
    (hY : ProfileLift p Y) (l : VelocityInterpolation (interior E) R)
    (hT : 0 < T) (hi : ∀ i, ends σ i ∈ Ioo 0 T)
    (hn : Multiplies T (fun t => A₀ t • Y) N) (hp : Transported P N)
    (hf : (∫ t in Icc 0 T, ‖f t‖^2) ≤ X) (hγ : γ ≤ 1)
    (hs : Fine dom γ (allowance dom h₀ Y A B C T X) C h) :
    ∃ d : Calibration.Cut dom T Δ γ h (sampleFactor γ (allowance dom h₀ Y A B C T X)) C σ l
      (wallLoad dom 1 f g₀) P, Matches d x q Y A₀ Q b₂ D₁ ∧ PriorValues d := by
  refine m.read_with_left op hr hY l a.normal hT a.order hi hn hp ?_
  intro r U hb
  obtain ⟨D,hD,hd⟩ := hs
  have h₀' : 0 ≤ allowance dom h₀ Y A B C T X := le_max_left _ _
  exact m.samples hγ h₀' hD hd
    (fun i => (a.slice hY i hf (hb i)).some) (fun i => a.limit hY i (hb i))

end SingleControl.Mesh
