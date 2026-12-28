module
public import SingleControl.SignedPassiveSource
public import SingleControl.PulseMotionMaterial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frozen packet representatives and one normalized delivered correction -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {Y₀ : H Ω} {L δ ρ e t : ℝ} {b ψ φ : ℝ → ℝ}
  {A E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ} {p : Densities c}
  {dom : Domain (interior A) Γ} {a : Setup f c p ψ}

variable {ι : Type} [Fintype ι] {u : ι → ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {prep : Calibration.Preparation b} {T B B₁ K O R M C d h ℓ : ℝ}
    {gain lo hi τ r : ℝ} {V : Plane → Plane}

open SingleControl.CollarWave (level_trace SpatialTiles)
variable {I : Set ℝ} {J : Inlet.Band p r} {Z : Inlet.Fibre p r → Prop}
  {χ : ℝ → ℝ} {a₀ : Setup f c p φ} {tube : Tube f A E δ}
  {s : Slot} {n : ℕ} {σ : Fin n → Slot} {am : Fin n → ℝ}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {duration : ℝ}

variable (src : TiledSource tube dom a₀ prep J I Z τ T ℓ M gain lo hi B K O ψ)

def TiledSource.setup : Setup f c p (fun s => p.u s * src.χ (p.u s)) :=
  change_trace tube dom a₀ (level_trace p src.smooth)

def TiledSource.unit : Scalar (interior A) := (src.family.atTime 0).Q 0

def TiledSource.state (s : Slot) (d : ℝ) := d • (src.family.atTime s.stop).Q
def TiledSource.grad (s : Slot) (d : ℝ) := d • (src.family.atTime s.stop).D

theorem TiledSource.stopped (s : Slot) (d : ℝ) :
    src.state s d s.stop = d • src.unit :=
  congrArg (d • ·) (src.family.ends s.stop).1

theorem TiledSource.sent {h : ℝ}
    (src : TiledSource tube dom a₀ prep J I Z τ T (gain*h) M gain lo hi B K O ψ)
    (hp : Calibrated dom c p a₀.Y₀ f E δ B a₀.θ J I Z τ T M gain h C duration Q) :
    ∃ w, Calibration.Delivered f A E δ B M K gain T lo hi h ψ (Q src.unit) w :=
  hp.deliver src.tiled

theorem TiledSource.train
    (hp : PacketPassage dom c p a₀.Y₀ f E δ B T ℓ h C duration Q)
    (hr : ∀ i, (σ i).r = T^6*ℓ) (ha : ∀ i, |am i| ≤ O) :
    Mesh.PassageBounds dom Q σ (fun i => src.state (σ i) (am i)) h C ∧
    ∀ i, ∃ W, TimePacket dom (σ i).r C (σ i).stop (src.state (σ i) (am i)) W :=
  hp.train (fun i => src.all _ (hr i) _ (ha i))

theorem TiledSource.sampled (Q : Scalar (interior A) →L[ℝ] Scalar (interior A))
    (s : Slot) (d : ℝ) : Q (src.state s d s.stop) = d • Q src.unit := by
  rw [src.stopped,map_smul]

def wallPulse (b : ℝ → ℝ) (s : Slot) (d : ℝ) := d • gamma b s.stop s.r
def driftPulse (b : ℝ → ℝ) (s : Slot) := -gamma b s.stop s.r

theorem TiledSource.trace (hr : s.r = T^6*ℓ) (d : ℝ) (ht : t ∈ Flux.times s.stop s.r) :
    TracePair (src.state s d t) (src.grad s d t)
      (wallPulse b s d t • Cone.Passive.pairing dom src.setup.q) := by
  rw [hr] at ht
  unfold wallPulse
  rw [hr]
  exact (src.family.atTime _).scaled_trace d ht

theorem TiledSource.passive (hr : s.r = T^6*ℓ) (d : ℝ) :
    PassiveFlux s (src.state s d)
      (Calibration.signedDrift (driftPulse b s) a₀.Y₀ (src.state s d) - src.grad s d) := by
  unfold driftPulse
  rw [hr]
  exact (src.family.atTime _).scaled_passive d s rfl hr

theorem TiledSource.graph (hr : s.r = T^6*ℓ) (d : ℝ) :
    ∀ᵐ t ∂volume.restrict (Flux.times s.stop s.r),
      DirichletGraph (src.state s d t - wallPulse b s d t • src.setup.value dom)
        (src.grad s d t - wallPulse b s d t • src.setup.diff dom) := by
  unfold wallPulse
  rw [hr]
  exact (src.family.atTime _).scaled_graph d

theorem TiledSource.square (hr : s.r = T^6*ℓ) (d : ℝ) :
    MemLp (src.grad s d) 2 (volume.restrict (Flux.times s.stop s.r)) := by
  rw [hr]
  exact (src.family.atTime _).scaled_gradient d

end SingleControl.Signed
