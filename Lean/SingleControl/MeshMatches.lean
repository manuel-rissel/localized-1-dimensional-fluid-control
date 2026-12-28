module
public import SingleControl.MeshCut
public import SingleControl.MeshFinalGrid
public import SingleControl.CalibrationCutGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Endpoint data for the calibrated grid -/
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

variable {b : ℝ}
  {d : Calibration.Cut dom T Δ γ h κ C σ l (wallLoad dom 1 f g₀) P}

/-- The endpoints are the original physical states. The passive train
vanishes both at time zero and at the final time. -/
structure Matches (d : Calibration.Cut dom T Δ γ h κ C σ l (wallLoad dom 1 f g₀) P)
    (x : Solenoidal (interior E)) (q : Scalar (interior E))
    (Y : H (interior E)) (A₀ : ℝ → ℝ)
    (Q : Scalar (interior E) →L[ℝ] Scalar (interior E))
    (b₂ : Fin n → ℝ → ℝ) (D₁ : Fin n → ℝ → Scalar (interior E)) : Prop where
  start : d.U 0 = x.val
  finish : d.U T = (recover dom q).val
  flow : d.Y = fun t => A₀ t • Y
  velocity : d.V = Y
  signals : d.σ = b₂
  passive : d.Q = D₁
  moved : d.moved = fun i => Q (d.old i)
  incoming : d.incoming = packet σ Q D₁
  drift : Multiplies T (fun t => A₀ t • Y) d.N

theorem Matches.final (a : Matches d x q Y A₀ Q b₂ D₁)
    (hb : 0 ≤ b) (hend : ∀ i, (σ i).stop ≤ b)
    (ha : ∀ᵐ t ∂volume.restrict (Icc b T), A₀ t = 0)
    (hg : ∀ᵐ t ∂volume.restrict (Icc b T), g₀ t = 0)
    {D : ℝ} (hc : d.Control D) (hd : C ≤ D) (hs : D*h ≤ 1) :
    FinalBalance l b f d.jet (Calibration.Cut.grid hc hd hs).U :=
  grid_final (Calibration.Cut.grid hc hd hs) hb hend
    (load_late dom hb f a.drift d.transport ha hg d.jet)

theorem Matches.values (a : Matches d x q Y A₀ Q b₂ D₁)
    {D : ℝ} (hc : d.Control D) (hd : C ≤ D) (hs : D*h ≤ 1) :
    (Calibration.Cut.grid hc hd hs).U 0 = x.val ∧
    vorticity (interior E) (Calibration.Cut.grid hc hd hs).U T = q := by
  constructor
  · exact (Calibration.without_zero d.packed).trans a.start
  apply vorticity_recovered dom
  change Calibration.without dom σ d.Q d.U T = _
  have hh : ∀ i, T ∉ (σ i).window := fun i hi => (lt_irrefl T) (d.packed.inside i hi).2
  rw [Calibration.without,active_off hh,map_zero,sub_zero]
  exact a.finish

end SingleControl.Mesh
