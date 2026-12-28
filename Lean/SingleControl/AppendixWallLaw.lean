module
public import SingleControl.AppendixWallCost

/-! # Independent drift and independent time-dependent wall lift on each enlarged slot -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {i : ι}
  {g T Δ C M B R X₀ : ℝ} {dom : Domain (interior A) Γ}
  {Q : ι → ℝ → Scalar (interior A)} {W : ℝ → Scalar (interior A)}
  {L : ι → ℝ → H (interior A)} {a : ℝ → ℝ} {V : H (interior A)}
  {F P D : ℝ → H (interior A)} {u : Flow} {z : Trace (interior A)}

def background {Ω : Set Plane} (z : Trace Ω) (F : ℝ → H Ω) (t : ℝ) :=
  turnField Ω (F t) - z.grad t - z.dt t

def shiftedFlux {Ω : Set Plane} (s : Slot) (Q : ℝ → Scalar Ω) (V : H Ω)
    (F D P L : ℝ → H Ω) (z : Trace Ω) (t : ℝ) :=
  advection s Q V P t - diffusion s L D t + turnField Ω (F t) - z.dt t

structure Balance (dom : Domain (interior A) Γ) (p : ι → Slot) (T B M : ℝ)
    (W : ℝ → Scalar (interior A)) (Q : ι → ℝ → Scalar (interior A)) (V : H (interior A))
    (a : ℝ → ℝ) (F D P : ℝ → H (interior A)) (L : ι → ℝ → H (interior A))
    (z : Trace (interior A)) : Prop where
  physical : PhysicalBalance dom T p W Q (fun t => a t • V) V F D P L
  field : Wind V
  bound : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖(a t • V : H (interior A)) x‖ ≤ M
  control : Continuous a
  amplitude : ∀ t ∈ Icc 0 T, |a t| ≤ B
  value : ∀ t ∈ Icc 0 T, ‖z.g t‖ ≤ B
  lift : ∀ t ∈ Icc 0 T, SmoothLift (z.g t) (z.grad t) B
  valid : z.Valid T
  graph : ∀ᵐ t ∂time T, DirichletGraph (remainder p Q W t - z.g t)
    (D t - pulseField p L t - z.grad t)
  diff : MemLp D 2 (time T)
  force : MemLp F 2 (time T)

theorem Balance.local_law (d : Balance dom p T B M W Q V a F D P L z)
    (hs : Isolated p i g) (hp : Packed T Δ p)
    (hq : TimePacket dom (p i).r C (p i).stop (Q i) u)
    (hr : (p i).r ≤ 1) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hR : B * ‖recover dom‖ ≤ R) :
    ∀ᵐ r ∂time (span (p i) g), let t := shift (p i) g r;
      let v := pre (p i) (Q i) W t - z.g t
      let w := diffusion (p i) (L i) D t - z.grad t
      DirichletGraph v w ∧
      TransportLaw v w (shiftedFlux (p i) (Q i) V F D P (L i) z t)
        (background z F t) (spill dom p i Q W a V t)
        (cost dom V B C ((p i).signal t)) R := by
  have ht := (slot_in_time hp i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  have hv := (slot_products hp d.physical.continuity hq hr hc hm d.control d.bound).2
  filter_upwards [Isolated.inside_ae p i g,hs.shifted ht (open_windows p T),
    hs.shifted ht d.graph,hs.shifted ht hv,hs.shifted ht d.physical.physical,
    hs.shifted ht (ae_restrict_mem measurableSet_Icc)]
    with r h ho hg hb hP ht'
  dsimp only [shiftedFlux,background]
  rw [hs.agrees (R := fun j => Flux.passive (p j) (Q j) V - L j) hp (d.physical.passive i) W h,
    hs.gradient hp L D h ho]
  have he := hs.transport hp d.field hP hb h (ho i)
  exact ⟨hg,transport d.field (d.lift _ ht') hg (d.amplitude _ ht') (d.value _ ht')
    (he.1.trans_le (packet_kinetic hq hr hc _)) hR he.2 _ _⟩

end SingleControl.AppendixWall
