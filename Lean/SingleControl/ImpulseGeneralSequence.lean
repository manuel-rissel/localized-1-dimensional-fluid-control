module
public import SingleControl.ImpulseGeneralPrepared
public import SingleControl.ImpulseGeneralFine
public import SingleControl.ConeFreeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cell identities and physical convergence data for a sequence of pulses -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.AppendixWall (Correction)
open SingleControl.Calibration (Wall)

variable {A Γ : Set Plane} {B J K T γ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {Z : Correction J T} {d : ∀ n, κ n → Wall J}
  {η : Type} [Fintype η] {M : Fields (interior A) η} {w : ∀ n, η → κ n × Fin m → ℝ}
  {b : ℝ} {F : Load (interior A) T} {x : H (interior A)}
  {g : Lp (H (interior A)) 2 (time T)}
  {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
  {Z₀ : ℝ → H (interior A)}

/-- The physical cell assumptions. U is multiplication by Y. The effective
velocity includes both the approximating background and the cell drift.
Strong convergence is measured by an L²-in-time majorant of the spatial
supremum error. The wall sequence only converges weakly. -/
structure Sequence (f : Frame J)
    (r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n))
    (η : Type) [Fintype η] (b : ℝ)
    (x : H (interior A)) (F : Load (interior A) T)
    (Z : Correction J T) (Z₀ : ℝ → H (interior A))
    (g : Lp (H (interior A)) 2 (time T)) where
  scale : Tendsto h atTop (𝓝 0)
  cell : ∀ n, Cells T (h n) (p n)
  fields : Fields (interior A) η
  weight : ∀ n, η → κ n × Fin m → ℝ
  cap : ℝ
  nonneg : 0 ≤ cap
  bound : ∀ n j i, |weight n j i| ≤ cap
  shift : Expansion A h fields weight
    (fun n i => ((r n).motion i).S) (fun n i => ((r n).motion i).F)
  wall : ∀ n, κ n → Wall J
  trace : ℕ → Correction J T
  step : ∀ n, StepWall (cell n) (wall n) (trace n)
  packet : Incoming f A h wall (fun n => (r n).incoming)
  weak : ∀ H : Correction J T →L[ℝ] ℝ,
    Tendsto (fun n => H (trace n)) atTop (𝓝 (H Z))
  U : Scalar (interior A) →L[ℝ] H (interior A)
  acts : ∀ u, ⇑(U u) =ᵐ[volume.restrict (interior A)] fun y => u y • V₀ y
  velocity : ℕ → ℝ → H (interior A)
  total : ∀ n, Multiplies T (velocity n) (fun t =>
    (r n).N t + (cell n).effective (r n).σ U fields (weight n) t)
  bounded : ∀ n, ∃ R, Velocity T R (velocity n)
  error : ℕ → Lp ℝ 2 (time T)
  distance : ∀ n, VelocityDistance (velocity n) Z₀ (error n)
  strong : Tendsto error atTop (𝓝 0)
  start : Tendsto (fun n => (r n).U 0) atTop (𝓝 x)
  load : Tendsto G atTop (𝓝 F)
  body : ℕ → Lp (H (interior A)) 2 (time T)
  force : Tendsto body atTop (𝓝 g)
  free : ∀ n, BodyOnly b (G n) (body n)
  off : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), (r n).a t = 0
  last : ∀ n i, (p n i).stop ≤ b

variable {ρ : ℕ → ℕ}

omit [∀ n, Fintype (κ n)] in
theorem Incoming.reindex {s : ∀ n, κ n × Fin m → Scalar (interior A)}
    (a : Incoming f A h d s) (hρ : Tendsto ρ atTop atTop) :
    Incoming (κ := fun i => κ (ρ i)) f A (h ∘ ρ) (fun i => d (ρ i)) (fun i => s (ρ i)) := by
  intro ξ hξ hz
  obtain ⟨ε,hε,he⟩ := a ξ hξ hz
  exact ⟨ε ∘ ρ,hε.comp hρ,hρ.eventually he⟩

omit [∀ n, Fintype (κ n)] in
theorem Expansion.reindex {S : ∀ n, κ n × Fin m → Set Plane}
    {H : ∀ n, κ n × Fin m → Plane → Plane}
    (a : Expansion A h M w S H) (hρ : Tendsto ρ atTop atTop) :
    Expansion (κ := fun i => κ (ρ i)) A (h ∘ ρ) M (fun i => w (ρ i))
      (fun i => S (ρ i)) (fun i => H (ρ i)) := by
  intro ξ hξ hz
  obtain ⟨d,ε,hd,hε,he⟩ := a ξ hξ hz
  exact ⟨d,ε ∘ ρ,hd,hε.comp hρ,hρ.eventually he⟩

def Sequence.reindex (a : Sequence f r η b x F Z Z₀ g) (hρ : Tendsto ρ atTop atTop) :
    Sequence (κ := fun i => κ (ρ i)) (p := fun i => p (ρ i)) (h := h ∘ ρ)
      (P := P ∘ ρ) (G := G ∘ ρ) f (fun i => r (ρ i)) η b x F Z Z₀ g where
  scale := a.scale.comp hρ
  cell i := a.cell (ρ i)
  fields := a.fields
  weight i := a.weight (ρ i)
  cap := a.cap
  nonneg := a.nonneg
  bound i := a.bound (ρ i)
  shift := a.shift.reindex hρ
  wall i := a.wall (ρ i)
  trace := a.trace ∘ ρ
  step i := a.step (ρ i)
  packet := a.packet.reindex hρ
  weak H := (a.weak H).comp hρ
  U := a.U
  acts := a.acts
  velocity := a.velocity ∘ ρ
  total i := a.total (ρ i)
  bounded i := a.bounded (ρ i)
  error := a.error ∘ ρ
  distance i := a.distance (ρ i)
  strong := a.strong.comp hρ
  start := a.start.comp hρ
  load := a.load.comp hρ
  body := a.body ∘ ρ
  force := a.force.comp hρ
  free i := a.free (ρ i)
  off i := a.off (ρ i)
  last i := a.last (ρ i)

end SingleControl.ImpulseGeneral
