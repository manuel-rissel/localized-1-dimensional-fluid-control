module
public import SingleControl.SignedPassiveMaterial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth local lifts and the actual incoming vectors of the signed mesh -/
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


theorem TiledSource.regular
    (mat : Material dom c a₀.Y₀ S Δ γ h C σ α A₀ η η₀ src.setup.q (wallTrain b σ am)
      (driftTrain b σ) (src.states σ am) (src.grads σ am))
    (hr : ∀ i, (σ i).r = T^6*ℓ) (hf : ∀ i, 0 < origin (σ i) (γ*h))
    (ho : StrictMono (ends σ)) (hc : ContDiff ℝ ∞ A₀)
    (hl : 0 ≤ limit) (ha : ∀ t ∈ Icc 0 S, |A₀ t| ≤ limit)
    (hv : ∀ i, (∫ t in Icc (origin (σ i) (γ*h)) (σ i).stop, |deriv A₀ t|) ≤ X₀)
    (hx : 1 ≤ X₀) (he : ∀ᵐ t ∂time S, η₀ t = A₀ t • a₀.q)
    (hs : SmoothLift (a₀.value dom) (a₀.diff dom) slope) :
    Regular mat a₀.q a₀.smooth src.setup.smooth limit slope X₀ := by
  refine ⟨hf,ho,a₀.wind,?_,hc,wall_train_smooth prep.smooth σ am,hl,ha,hv,hx,he,
    a₀.vanishes,src.setup.vanishes,a₀.datum,src.setup.datum,hs,fun i => src.square (hr i) _,
    fun i => src.graph (hr i) _⟩
  rw [show α = fun t => A₀ t + Mesh.total (driftTrain b σ) t from funext mat.split]
  exact hc.continuous.add (continuous_finsetSum _ fun i _ =>
    (drift_train_smooth prep.smooth σ i).continuous)

theorem TiledSource.incoming (σ : Fin n → Slot) (am : Fin n → ℝ)
    (Q : Scalar (interior A) →L[ℝ] Scalar (interior A)) (i : Fin n) :
    Mesh.packet σ Q (src.states σ am) i = am i • Q src.unit :=
  src.sampled Q (σ i) (am i)

end SingleControl.Signed
