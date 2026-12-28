module
public import SingleControl.ConeHeatTrace

/-! # Classical and variational data for the very same passive packets -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}
variable {s : Slot} {t : ℝ}

open SingleControl.Cone.Rough
variable {L δ θ : ℝ} {f : Frame L} {A E : Set Plane}
  {c : Arcs (interior A) Γ} {p : Densities c} {φ : ℝ → ℝ}
  {h : Domain (interior A) Γ} {a : Setup f c p φ} {C D₀ : ℝ}


structure Packet (h : Domain (interior A) Γ) (a : Setup f c p φ) (s : Slot) where
  Q : ℝ → Scalar (interior A)
  D : ℝ → H (interior A)
  flow : Flow
  solves : ForSlot f A a.Y (fullTrace f a.θ φ) s flow
  cont : ContinuousOn Q (Flux.times s.stop s.r)
  grad : ContinuousOn D (Flux.times s.stop s.r)
  represents : ∀ t ∈ Flux.times s.stop s.r, ⇑(Q t) =ᵐ[volume.restrict (interior A)] flow t
  gradient : ∀ t ∈ s.window, ⇑(D t) =ᵐ[volume.restrict (interior A)] Spatial.gradient (flow t)
  balance : PassiveFlux s Q (Flux.passive s Q a.Y₀ - D)
  trace : ∀ t ∈ Flux.times s.stop s.r, TracePair (Q t) (D t) (s.signal t • pairing h a.q)
  graph : ∀ t ∈ Flux.times s.stop s.r,
    DirichletGraph (Q t - s.signal t • read h a.smooth.continuous)
      (D t - s.signal t • read h (smooth_gradient a.smooth).continuous)

theorem Setup.packet (a : Setup f c p φ) (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (s : Slot) : Nonempty (Packet h a s) := by
  have h₀ : pulse s =ᶠ[𝓝 0] 0 := signal_off s.valid s.A s.r
  obtain ⟨b⟩ := lifted h (pow_pos s.pos 2) a.field (signal_smooth s.valid s.A s.r) h₀ a.smooth
  refine ⟨⟨b.Q h a.smooth,b.L h a.smooth,elapsed s.stop s.r b.value,
    classical tube s.valid s.pos a.smooth a.wall b s.stop,
    b.cont_Q h a.smooth,b.cont_L h a.smooth,
    fun _ ht => b.Q_ae h a.smooth ht,fun _ ht => b.L_ae h a.smooth ht,
    b.passive_flux h a.smooth a.field a.represents,
    fun _ ht => b.trace h a.smooth a.vanishes a.datum ht,?_⟩⟩
  intro t ht
  change DirichletGraph
    (b.p.u (since s t) + pulse s (since s t) • read h a.smooth.continuous -
      s.signal t • read h a.smooth.continuous)
    (b.p.G (since s t) + pulse s (since s t) • read h (smooth_gradient a.smooth).continuous -
      s.signal t • read h (smooth_gradient a.smooth).continuous)
  rw [pulse_since,
    add_sub_cancel_right,add_sub_cancel_right]
  exact (b.p.poisson _ (since_in (s := s) ht)).graph

theorem Packet.transfer (b : Packet h a s) {P : ℝ → Scalar (interior A)}
    (hp : TimePacket h s.r C s.stop P b.flow) (hc : C ≤ D₀) :
    TimePacket h s.r D₀ s.stop b.Q b.flow := by
  have he (t : ℝ) (ht : t ∈ Flux.times s.stop s.r) : b.Q t = P t :=
    Lp.ext ((b.represents t ht).trans (hp.represents t ht).symm)
  refine ⟨b.cont,b.represents,⟨fun t ht => (hp.data.mass t ht).trans hc,hp.data.integrable,
    hp.data.timeNorm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)),
    fun t ht ψ hψ => (hp.data.energy t ht ψ hψ).mono s.pos hc⟩,?_,?_,hp.normCont⟩
  · intro t ht
    rw [he t ht]
    exact (hp.physical t ht).mono hc
  · intro t ht
    rw [he t ht]
    exact hp.fourth t ht

theorem Setup.bounds (a : Setup f c p φ) (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (hφ : SingleControl.Inlet.Trace c φ) {m : ℕ} (d : ListData m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ j, ∀ s : Slot,
      s.shape = d.shape j → s.A = d.A j → s.r = ρ → ∀ b : Packet h a s,
      TimePacket h s.r C s.stop b.Q b.flow := by
  have hv (j : Fin m) := f.profiles a.field.smooth (a.aligned.smooth hφ)
    (fullTrace_periodic f a.θ φ) (d.valid j) (d.A j)
  choose C hC he using fun j => tube.time_packet h (hv j)
    (contDiff_const.smul a.field.smooth) 0
  let K := ∑ j, C j
  have hb (j) : C j ≤ K := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)
  refine ⟨K,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  filter_upwards [eventually_all.mpr he] with ρ hr
  intro j s h₁ h₂ h₃ b
  have ha := b.solves.1
  have hw := b.solves.2
  rw [h₁,h₂,h₃] at ha hw
  obtain ⟨P,hp⟩ := (hr j s.stop b.flow ha hw).1
  rw [← h₃] at hp
  exact b.transfer hp (hb j)

end SingleControl.Cone.Passive
