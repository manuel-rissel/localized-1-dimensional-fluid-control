module
public import SingleControl.ClockEstimates
public import SingleControl.CalibrationAttempt
public import SingleControl.SignedPassiveRegular
public import SingleControl.MeshRegularRead
public import SingleControl.SignedGridLimit
public import SingleControl.SignedBoundary
public import SingleControl.CollarClockLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Time amplitudes and the realized drift mass -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 1800000



open Planar.ArcControl SingleControl.JointWall SingleControl.Signed
open SingleControl.Cone.Passive
open SingleControl.Pulse.Cartesian.LocalPath (sampleFactor)
open SingleControl.Calibration (scaled scaled_eq Measured Channel Attempt)
variable {T a b s θ h ρ d κ R M C H₀ C₁ R₁ R₂ N P X₀ slope limit Δ η ε err : ℝ}
  {Γ A E : Set Plane} {dom : Domain (interior A) Γ} {c : Arcs (interior A) Γ}
  {p : Densities c} {L δ gain lo hi τ r B K O : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {v₀ : Setup f c p p.u}
  {I : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {ψ w α β : ℝ → ℝ} {prep : Calibration.Preparation w}
  {n : ℕ} {σ : Fin n → Pulse.Slot}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {x : Solenoidal (interior A)} {j : Reset.Drive (interior A) T}
  {g g₀ : Signals c T} {l : VelocityInterpolation (interior A) P}
  {z : Scalar (interior A)} {u : Lp ℝ 2 (time T)}
  {op : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

def sampleBudget (dom : Domain (interior A) Γ) (v₀ : Setup f c p p.u) (limit slope C T X₀ : ℝ) :=
  Mesh.allowance dom v₀.smooth v₀.Y₀ limit slope C T X₀

theorem scaled_ident (hu : ⇑u =ᵐ[time T] α)
    (hg : ∀ᵐ t ∂time T, g₀ t = α t • v₀.q) : g₀ = scaled v₀.q u := by
  apply Lp.ext
  filter_upwards [hu,hg,scaled_eq v₀.q u] with t ht hg' hs
  rw [hs,ht,hg']

theorem Timing.drift_mass (m : Timing T a b h ρ σ) (hw : Calibration.Preparation w)
    (hr : ρ = R*h) (i : Fin n) :
    (∫ t in Flux.times (σ i).stop (σ i).r, driftTrain w σ i t) = (-R*mass w)*h := by
  unfold driftTrain driftPulse
  simp only [Pi.neg_apply,integral_neg]
  rw [gamma_integral _ _ (σ i).pos,m.radius,hr,prep_mass hw]
  ring

end SingleControl.Clock
