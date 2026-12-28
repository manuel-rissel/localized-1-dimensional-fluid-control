module
public import SingleControl.MeshEnergySlice
public import SingleControl.MeshSampleVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth wall data and the pre-jump limits -/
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

/-- Smooth lifts, variation and strong passive boundary values.
Both boundary coefficients can have either sign. -/
structure Regular (m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁)
    (q₀ : Cone.Rough.BoundaryData c) (h₀ : ContDiff ℝ ∞ ζ₀)
    (h₁ : ContDiff ℝ ∞ ζ₁) (A B X : ℝ) : Prop where
  first : ∀ i, 0 < origin (σ i) (γ*h)
  order : StrictMono (ends σ)
  wind : Wind Y
  normal : Continuous α
  smooth : ContDiff ℝ ∞ A₀
  pulse : ∀ i, ContDiff ℝ ∞ (b₁ i)
  nonneg : 0 ≤ A
  amplitude : ∀ t ∈ Icc 0 T, |A₀ t| ≤ A
  variation : ∀ i, (∫ t in Icc (origin (σ i) (γ*h)) (σ i).stop, |deriv A₀ t|) ≤ X
  one : 1 ≤ X
  base : ∀ᵐ t ∂time T, g₀ t = A₀ t • q₀
  wall₀ : OnWall c ζ₀
  wall₁ : OnWall c ζ₁
  data₀ : ⇑q₀ =ᵐ[Cone.Inlet.ds c] ζ₀ ∘ c.ξ
  data₁ : ⇑q₁ =ᵐ[Cone.Inlet.ds c] ζ₁ ∘ c.ξ
  lift : SmoothLift (read dom h₀.continuous) (read dom (smooth_gradient h₀).continuous) B
  square : ∀ i, MemLp (L₁ i) 2 (volume.restrict (Flux.times (σ i).stop (σ i).r))
  graph : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (σ i).stop (σ i).r),
    DirichletGraph (D₁ i t - b₁ i t • read dom h₁.continuous)
      (L₁ i t - b₁ i t • read dom (smooth_gradient h₁).continuous)

variable {m : Material dom c Y T Δ γ h C σ α A₀ g g₀ q₁ b₁ b₂ D₁ L₁}
  (op : PassageBounds dom Q σ D₁ h C)
  (a : Regular m q₀ h₀ h₁ A B X)

include a in
theorem Regular.on_pair (i : Fin n) :
    OnPair c g σ i (γ*h) ζ₀ ζ₁ A₀ (b₁ i) := by
  apply local_trace _ m.wall _ a.data₀ a.data₁
  · exact fun j => (slot_in_time m.packed j
      (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  filter_upwards [m.signals,a.base] with t ht he
  exact ht.trans (congrArg (· + total b₁ t • q₁) he)

include a in
theorem Regular.limit (hY : ProfileLift p Y) (i : Fin n)
    (hb : Before dom Y 0 x f α g Q (ends σ) r U i) :
    Tendsto (remainder σ D₁ (vorticity (interior E) U)) (𝓝[<] (σ i).stop)
      (𝓝 (old σ r D₁ i)) := by
  obtain ⟨_,hd⟩ := m.path i
  exact hb.rough_limit m.schedule a.order hY a.normal (a.first i) a.smooth (a.pulse i)
    h₀ h₁ a.wall₀ a.wall₁ (a.on_pair i) m.packed hd.cont

end SingleControl.Mesh
