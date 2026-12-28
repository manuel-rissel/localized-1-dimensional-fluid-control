module
public import SingleControl.AppendixWallPacket
public import SingleControl.AppendixWallSlices

/-! # Classical passive packets with independent smooth scalar profiles -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

open SingleControl.Cone.Passive
open Planar.WallData (read read_ae)
variable {L δ C C₁ : ℝ} {f : Frame L} {A E Γ : Set Plane} {h : Domain (interior A) Γ}
  {Y : Plane → Plane} {V : H (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}
  {s : Slot} {φ : ℝ → ℝ} {p : Switched.Stream}
  {m n : ℕ}

structure WallPacket (h : Domain (interior A) Γ) (f : Frame L) (Y : Plane → Plane)
    (V : H (interior A)) (φ : ℝ → ℝ) (p : Switched.Stream) (s : Slot) where
  Q : ℝ → Scalar (interior A)
  D : ℝ → H (interior A)
  flow : Flow
  solves : ForSlot f A Y φ s flow
  cont : ContinuousOn Q (Flux.times s.stop s.r)
  grad : ContinuousOn D (Flux.times s.stop s.r)
  represents : ∀ t ∈ Flux.times s.stop s.r, ⇑(Q t) =ᵐ[volume.restrict (interior A)] flow t
  gradient : ∀ t ∈ s.window, ⇑(D t) =ᵐ[volume.restrict (interior A)] Spatial.gradient (flow t)
  balance : PassiveFlux s Q (Flux.passive s Q V - D)
  graph : ∀ t ∈ Flux.times s.stop s.r,
    DirichletGraph (Q t - s.signal t • read h p.smooth.continuous)
      (D t - s.signal t • read h (smooth_gradient p.smooth).continuous)

theorem packet (hy : Field M Y)
    (he : ⇑V =ᵐ[volume.restrict (interior A)] fun x => vector (Y x))
    (hw : ∀ t, p.ψ (f.point t) = φ t) (tube : Tube f A E δ)
    (h : Domain (interior A) Γ) (s : Slot) : Nonempty (WallPacket h f Y V φ p s) := by
  have h₀ : pulse s =ᶠ[𝓝 0] 0 := signal_off s.valid s.A s.r
  obtain ⟨b⟩ := lifted h (pow_pos s.pos 2) hy (signal_smooth s.valid s.A s.r) h₀ p.smooth
  refine ⟨⟨b.Q h p.smooth,b.L h p.smooth,elapsed s.stop s.r b.value,
    classical tube s.valid s.pos p.smooth hw b s.stop,
    b.cont_Q h p.smooth,b.cont_L h p.smooth,
    fun _ ht => b.Q_ae h p.smooth ht,fun _ ht => b.L_ae h p.smooth ht,
    b.passive_flux h p.smooth hy he,
    ?_⟩⟩
  intro t ht
  change DirichletGraph
    (b.p.u (since s t) + pulse s (since s t) • read h p.smooth.continuous -
      s.signal t • read h p.smooth.continuous)
    (b.p.G (since s t) + pulse s (since s t) • read h (smooth_gradient p.smooth).continuous -
      s.signal t • read h (smooth_gradient p.smooth).continuous)
  rw [pulse_since,
    add_sub_cancel_right,add_sub_cancel_right]
  exact (b.p.poisson _ (since_in (s := s) ht)).graph

theorem WallPacket.transfer (b : WallPacket h f Y V φ p s) {P : ℝ → Scalar (interior A)}
    (hp : TimePacket h s.r C s.stop P b.flow) (hc : C ≤ C₁) :
    TimePacket h s.r C₁ s.stop b.Q b.flow := by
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

theorem packet_bounds {φ : Fin m → ℝ → ℝ} {p : Fin m → Switched.Stream}
    (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hy : ContDiff ℝ ∞ Y) (V : H (interior A))
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (d : ListData m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ j, ∀ s : Slot,
      s.shape = d.shape j → s.A = d.A j → s.r = ρ → ∀ b : WallPacket h f Y V (φ j) (p j) s,
      TimePacket h s.r C s.stop b.Q b.flow := by
  have hv (j : Fin m) := f.profiles hy (hφ j) (hper j) (d.valid j) (d.A j)
  choose C hC he using fun j => tube.time_packet h (hv j)
    (contDiff_const.smul hy) 0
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


end SingleControl.AppendixWall
