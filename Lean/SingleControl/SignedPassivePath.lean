module
public import SingleControl.SignedPassiveFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical passive paths and their continuous representatives -/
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


/-- Cartesian and variational descriptions of one signed pulse. The
smooth compactly supported shape need not have zero integral. -/
structure SlotPath (dom : Domain (interior A) Γ) (a : Setup f c p ψ) (b : ℝ → ℝ)
    (ρ e : ℝ) where
  Q : ℝ → Scalar (interior A)
  D : ℝ → H (interior A)
  W : Flow
  classical : ClassicalFlow A (-a.Y) b e ρ W
  boundary : Cartesian.BoundaryData f W (fullTrace f a.θ ψ) b e ρ
  cont : ContinuousOn Q (Flux.times e ρ)
  grad : ContinuousOn D (Flux.times e ρ)
  represents : ∀ t ∈ Flux.times e ρ, ⇑(Q t) =ᵐ[volume.restrict (interior A)] W t
  gradient : ∀ t ∈ Ioo (e-ρ^2) e, ⇑(D t) =ᵐ[volume.restrict (interior A)] Spatial.gradient (W t)
  trace : ∀ t ∈ Flux.times e ρ, TracePair (Q t) (D t)
    (gamma b e ρ t • Cone.Passive.pairing dom a.q)
  graph : ∀ t ∈ Flux.times e ρ,
    DirichletGraph (Q t - gamma b e ρ t • read dom a.smooth.continuous)
      (D t - gamma b e ρ t • read dom (smooth_gradient a.smooth).continuous)
  initial : Q (e-ρ^2) = 0 ∧ D (e-ρ^2) = 0
  flux : IntervalFlux (e-ρ^2) e Q (Calibration.signedDrift (-gamma b e ρ) a.Y₀ Q - D)
  square : MemLp (Calibration.signedDrift (-gamma b e ρ) a.Y₀ Q - D) 2
    (volume.restrict (Flux.times e ρ))

theorem SlotPath.passive {s : Slot} (q : SlotPath dom a b s.r s.stop) :
    PassiveFlux s q.Q (Calibration.signedDrift (-gamma b s.stop s.r) a.Y₀ q.Q - q.D) :=
  ⟨q.initial.1,q.flux,q.square⟩

theorem SlotPath.passive_at (q : SlotPath dom a b ρ e) (s : Slot)
    (he : s.stop = e) (hr : s.r = ρ) :
    PassiveFlux s q.Q (Calibration.signedDrift (-gamma b e ρ) a.Y₀ q.Q - q.D) := by
  subst e ρ
  exact q.passive

/-- All stop times are translations of one normalized state on the
same time interval. In particular the terminal fields agree exactly. -/
structure SlotFamily (dom : Domain (interior A) Γ) (a : Setup f c p ψ) (b : ℝ → ℝ)
    (ρ : ℝ) where
  atTime : ∀ e, SlotPath dom a b ρ e
  common : ∀ e t, (atTime e).W (t+e) = (atTime 0).W t
  commonQ : ∀ e t, (atTime e).Q (t+e) = (atTime 0).Q t
  commonD : ∀ e t, (atTime e).D (t+e) = (atTime 0).D t

theorem SlotFamily.ends (q : SlotFamily dom a b ρ) (e : ℝ) :
    (q.atTime e).Q e = (q.atTime 0).Q 0 ∧ (q.atTime e).D e = (q.atTime 0).D 0 ∧
    (q.atTime e).W e = (q.atTime 0).W 0 := by
  simpa only [zero_add] using And.intro (q.commonQ e 0) (And.intro (q.commonD e 0) (q.common e 0))

theorem passive_family (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (a : Setup f c p ψ) (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 1) (hr : 0 < ρ) :
    Nonempty (SlotFamily dom a b ρ) := by
  obtain ⟨d⟩ := heater_exists dom a hb hs hr
  have hv := fun e => prep_classical tube hb hs hr a.smooth a.wall d e
  have hf := heat_flux d dom hb hr
  let q : ∀ e, SlotPath dom a b ρ e :=
    fun e => ⟨heatQ dom d e,heatD dom d e,elapsed e ρ d.value,(hv e).1,(hv e).2,
      heatQ_cont d dom e hb,heatD_cont d dom e hb,
      fun _ ht => d.state_ae dom a.smooth (elapsed_mem ht),
      fun _ ht => d.gradState_ae dom a.smooth (elapsed_mem' ht),
      fun _ ht => heat_trace d dom hr ht,fun _ ht => heat_graph d dom hr ht,
      heat_start d dom hs e,(hf e).1,(hf e).2⟩
  refine ⟨⟨q,?_,?_,?_⟩⟩ <;> intro e t <;>
    simp only [q,elapsed,heatQ,heatD,show t+e-(e-ρ^2) = t-(0-ρ^2) by ring]

end SingleControl.Signed
