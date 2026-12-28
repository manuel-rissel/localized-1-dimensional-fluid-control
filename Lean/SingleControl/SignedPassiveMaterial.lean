module
public import SingleControl.SignedPassiveTrain
public import SingleControl.MeshRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Material data for a train of signed preparation pulses -/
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
open SingleControl.Mesh
open SingleControl.Pulse.Cartesian.SlotEnergy

variable {S Δ γ limit slope X₀ : ℝ}
  {α A₀ : ℝ → ℝ} {η η₀ : Signals c S}


def wallTrain (b : ℝ → ℝ) (σ : Fin n → Slot) (am : Fin n → ℝ) (i : Fin n) :=
  wallPulse b (σ i) (am i)
def driftTrain (b : ℝ → ℝ) (σ : Fin n → Slot) (i : Fin n) := driftPulse b (σ i)
def TiledSource.states (σ : Fin n → Slot) (am : Fin n → ℝ) (i : Fin n) :=
  src.state (σ i) (am i)
def TiledSource.grads (σ : Fin n → Slot) (am : Fin n → ℝ) (i : Fin n) :=
  src.grad (σ i) (am i)

theorem wall_train_smooth (hb : ContDiff ℝ ∞ b) (σ : Fin n → Slot) (am : Fin n → ℝ)
    (i : Fin n) : ContDiff ℝ ∞ (wallTrain b σ am i) :=
  (gamma_smooth hb _ _).const_smul (am i)

theorem drift_train_smooth (hb : ContDiff ℝ ∞ b) (σ : Fin n → Slot)
    (i : Fin n) : ContDiff ℝ ∞ (driftTrain b σ i) :=
  (gamma_smooth hb _ _).neg

theorem TiledSource.material
    (hp : PacketPassage dom c p a₀.Y₀ f E δ B T ℓ h C duration Q)
    (hr : ∀ i, (σ i).r = T^6*ℓ) (ha : ∀ i, |am i| ≤ O)
    (hC : 0 ≤ C) (pack : Packed S Δ σ)
    (hs : History.Started Finset.univ (begins σ) (ends σ) γ h S)
    (hc : C*h ≤ 1) (hw : T^6*ℓ ≤ C*h)
    (hm : ∀ i, (σ i).bound ≤ C*h) (hb : T^6*ℓ*Pulse.mass b ≤ C*h)
    (hv : Velocity S C (fun t => A₀ t • a₀.Y₀))
    (hy : ∀ᵐ x ∂volume.restrict (interior A), ‖a₀.Y₀ x‖ ≤ C)
    (hn : ∀ t, α t = A₀ t + Mesh.total (driftTrain b σ) t)
    (he : ∀ᵐ t ∂time S, η t = η₀ t + Mesh.total (wallTrain b σ am) t • src.setup.q) :
    Material dom c a₀.Y₀ S Δ γ h C σ α A₀ η η₀ src.setup.q (wallTrain b σ am)
      (driftTrain b σ) (src.states σ am) (src.grads σ am) := by
  refine ⟨hC,pack,hs,hc,fun i => (hr i).trans_le hw,hm,?_,
    fun i => (drift_train_smooth prep.smooth σ i).continuous,hv,hy,
    fun i => scaled_support prep.support (σ i) (am i),
    fun i => (gamma_support prep.support (σ i)).2,hn,he,
    fun i t ht => src.trace (hr i) (am i) ht,
    fun i => src.passive (hr i) (am i),(src.train hp hr ha).2⟩
  intro i
  unfold driftTrain driftPulse
  rw [gamma_budget _ _ (σ i).pos,hr i]
  exact hb

end SingleControl.Signed
