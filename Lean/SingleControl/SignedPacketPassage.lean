module
public import SingleControl.SignedThin
public import SingleControl.CalibrationDelivery
public import SingleControl.MeshMaterial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common mesh estimate for arbitrary incident passive packets -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl SingleControl.CollarWave
open SingleControl.Pulse.Cartesian
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {A E Γ S : Set Plane} {dom : Domain (interior A) Γ}
  {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
  {L δ B M T h h₀ C D θ K r R ℓ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {u : ι → ℝ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}
  {prep : Calibration.Preparation b} {Z : Plane → Plane} {W : Flow}
  {v : Cut.Passage (interior A)} {G : Plane → Plane}
  {Q : Scalar (interior A) →L[ℝ] Scalar (interior A)}
  {n : ℕ} {σ : Fin n → Pulse.Slot} {s : Pulse.Slot}
  {z : ℝ → Scalar (interior A)} {P : Fin n → ℝ → Scalar (interior A)}


/-- Preserve the actual scalar representative used by the passive
equation when estimating its kinetic and fourth moment bounds. -/
theorem packet_transfer {y : ℝ → Scalar (interior A)}
    (hp : TimePacket dom s.r C s.stop y W) (hc : C ≤ D)
    (hz : ∀ t ∈ Flux.times s.stop s.r, ⇑(z t) =ᵐ[volume.restrict (interior A)] W t) :
    TimePacket dom s.r D s.stop z W := by
  have he (t : ℝ) (ht : t ∈ Flux.times s.stop s.r) : z t = y t :=
    Lp.ext ((hz t ht).trans (hp.represents t ht).symm)
  refine ⟨hp.cont.congr he,hz,⟨fun t ht => (hp.data.mass t ht).trans hc,hp.data.integrable,
    hp.data.timeNorm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)),
    fun t ht ψ hψ => (hp.data.energy t ht ψ hψ).mono s.pos hc⟩,?_,?_,hp.normCont⟩
  · intro t ht
    rw [he t ht]
    exact (hp.physical t ht).mono hc
  · intro t ht
    rw [he t ht]
    exact hp.fourth t ht

/-- An incident packet can vary in shape, time, strength, wall windows
and preparation parameter from one slot to another. -/
def IncidentPacket (f : Frame L) (A E : Set Plane) (δ B T ℓ : ℝ)
    (s : Pulse.Slot) (z : ℝ → Scalar (interior A)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℝ) (a : ι → ℝ → ℝ)
    (b : ℝ → ℝ) (prep : Calibration.Preparation b) (K : ℝ) (Z : Plane → Plane) (W : Flow),
    Calibration.Packet f A E δ Z prep B K T ℓ s.r s.stop u a W ∧
      ∀ t ∈ Flux.times s.stop s.r, ⇑(z t) =ᵐ[volume.restrict (interior A)] W t

/-- One common operator before choosing the number of slots and their data. -/
structure PacketPassage (dom : Domain (interior A) Γ) (c : Arcs (interior A) Γ)
    (p : Densities c) (Y : H (interior A)) (f : Frame L) (E : Set Plane)
    (δ B T ℓ h C duration : ℝ) (Q : Scalar (interior A) →L[ℝ] Scalar (interior A)) : Prop where
  kick : Mesh.Kick dom c Y p.u Q (-duration) duration
  contract : ∀ z, ‖Q z‖ ≤ ‖z‖
  displace : ∀ z, ‖Pulse.Cartesian.recover dom (Q z-z)‖ ≤ C*h*‖z‖
  packet : ∀ s z, IncidentPacket f A E δ B T ℓ s z →
    (∃ W, TimePacket dom s.r C s.stop z W) ∧ PhysicalBounds dom s.r C (Q (z s.stop))

variable {duration : ℝ}

theorem PacketPassage.train (hp : PacketPassage dom c p Y f E δ B T ℓ h C duration Q)
    (hs : ∀ i, IncidentPacket f A E δ B T ℓ (σ i) (P i)) :
    Mesh.PassageBounds dom Q σ P h C ∧
    ∀ i, ∃ W, TimePacket dom (σ i).r C (σ i).stop (P i) W :=
  ⟨⟨hp.contract,hp.displace,fun i => (hp.packet _ _ (hs i)).2⟩,
    fun i => (hp.packet _ _ (hs i)).1⟩

theorem fluid_closed (tube : Tube f A E δ) : closure (interior A) = A := by
  refine Subset.antisymm (closure_minimal interior_subset tube.compact.isClosed) ?_
  intro x hx
  by_cases h : x ∈ interior A
  · exact subset_closure h
  have hw : x ∈ frontier A := ⟨subset_closure hx,h⟩
  rw [← tube.wall_interior] at hw
  exact hw.1

end SingleControl.Signed
