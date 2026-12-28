module

public import SingleControl.PulseRemainder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivation of the local formulation from the physical flux
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C M : ℝ} {dom : Domain (interior A) Γ}
  {W : ℝ → (Scalar (interior A))} {Q : ι → ℝ → (Scalar (interior A))} {V : (H (interior A))} {Y : ℝ → (H (interior A))}
  {F D P : ℝ → (H (interior A))} {L : ι → ℝ → (H (interior A))}
  {g : ℝ → X (interior A) → ℝ} {G : Load (interior A) T}

open SlotEnergy
variable {γ h B : ℝ} {u : SingleControl.Cone.Rough.V (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : ι → Flow}

private theorem finite_dual (l : VelocityInterpolation (interior A) K)
    (u : SingleControl.Cone.Rough.V (interior A) T) (G : Load (interior A) T) {R : ℝ}
    (hb : ∀ᵐ t ∂time T, ‖val (interior A) (u t)‖ ≤ R) :
    MemLp (rhs l 1 u G) 2 (time T) := by
  apply MemLp.add _ (Lp.memLp G)
  exact velocityRHS_memLp l 1 (Lp.memLp u) MemLp.zero hb

structure PhysicalData (dom : Domain (interior A) Γ) (T γ h B C M : ℝ) (p : ι → Slot)
    (W : ℝ → (Scalar (interior A))) (G : Load (interior A) T) where
  Q : ι → ℝ → (Scalar (interior A))
  Y : ℝ → (H (interior A))
  lift : (H (interior A))
  F : ℝ → (H (interior A))
  D : ℝ → (H (interior A))
  P : ℝ → (H (interior A))
  L : ι → ℝ → (H (interior A))
  g : ℝ → X (interior A) → ℝ
  flow : ι → Flow
  physical : PhysicalBalance dom T p W Q Y lift F D P L
  drift : ∀ᵐ x ∂volume.restrict (interior A), ‖lift x‖ ≤ M
  measurable : AEStronglyMeasurable Y (time T)
  velocity : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ M
  trace : ∀ᵐ t ∂time T, TracePair (remainder p Q W t) (D t-pulseField p L t) (g t)
  load : ∀ᵐ t ∂time T, LinearLoad (remainder p Q W t) (F t) (Y t) (g t) (G t)
  packet : ∀ i, TimePacket dom (p i).r C (p i).stop (Q i) (flow i)
  slice : ∀ i, Slice dom (p i) (γ*h) B (remainder p Q W) (Q i) Y

namespace PhysicalData
variable (a : PhysicalData dom T γ h B C M p W G)
include a

theorem graph :
    ∃ u : SingleControl.Cone.Rough.V (interior A) T,
      (∀ᵐ t ∂time T, val (interior A) (u t) = recover dom (remainder p a.Q W t)) ∧
      ∃ L : ℝ, ∀ᵐ t ∂time T, ‖recover dom (remainder p a.Q W t)‖ ≤ L :=
  remainder_graph dom p a.physical.continuity (fun i => (a.packet i).cont)

theorem packet_terms (hc : 0 ≤ C) (hm : 0 ≤ M) (hg : 0 ≤ γ*h) (hp : Packed T Δ p)
    (hr : ∀ i, (p i).r ≤ 1) (hZ : AEStronglyMeasurable (remainder p a.Q W) (time T)) :
    (∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r),
      Flux.Valid dom (a.Q i t) (remainder p a.Q W t) (a.Y t)) ∧
    SquareField p (fun i => Flux.total dom (p i) (a.Q i) (remainder p a.Q W) a.Y a.lift) := by
  obtain ⟨D,_,hd⟩ := Flux.nonlinear dom C M hc hm
  have he (i : ι) : ∃ S : ℝ, 0 ≤ S ∧
      (∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r), ‖remainder p a.Q W t‖ ≤ S) ∧
      Flux.Bounds dom (a.Q i) (remainder p a.Q W) a.Y (p i).r (p i).stop S D := by
    obtain ⟨S,hs,_,_,hh⟩ := (a.slice i).peak hg
    have hi := slot_in_time hp i
    exact ⟨S,hs,hh,hd _ _ (p i).pos (hr i) _ _ (a.packet i) _
      (a.measurable.mono_set hi) (ae_restrict_of_ae_restrict_of_subset hi a.velocity)
      S hs _ (hZ.mono_set hi) hh⟩
  choose S hs hb hh using he
  refine ⟨fun i => (hh i).valid,fun i => (hh i).total_square hm a.drift
    (hZ.mono_set (slot_in_time hp i)) (hb i) (hs i) hc ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((a.packet i).physical t ht).speed

theorem local_path (l : VelocityInterpolation (interior A) K)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hg : 0 ≤ γ*h) (hp : Packed T Δ p)
    (hr : ∀ i, (p i).r ≤ 1) :
    ∃ (u : SingleControl.Cone.Rough.V (interior A) T)
      (q : LocalPath dom T γ h B C M p (remainder p a.Q W) l G u),
      q.W = a.lift ∧ q.flow = a.flow := by
  obtain ⟨u,hu,hr'⟩ := a.graph
  have hd : MemLp (rhs l 1 u G) 2 (time T) := by
    obtain ⟨R,hR⟩ := hr'
    exact finite_dual l u G ((hu.and hR).mono (fun _ h => h.1.symm ▸ h.2))
  have hz : AEStronglyMeasurable (remainder p a.Q W) (time T) := by
    refine ((curl (interior A)).comp_memLp' (Lp.memLp u)).aestronglyMeasurable.congr ?_
    filter_upwards [hu] with t ht
    have he : u t = reconstruction dom.curl_bijective (remainder p a.Q W t) :=
      val_injective dom.isOpen ht
    change curl (interior A) (u t) = _
    rw [he,curl_reconstruction]
  obtain ⟨hv,hs⟩ := a.packet_terms hc hm hg hp hr hz
  refine ⟨u,{
    P := a.Q
    Y := a.Y
    W := a.lift
    flow := a.flow
    prior := fun i => (a.slice i).prior (span (p i) (γ*h))
    packet := a.packet
    slice := a.slice
    old := fun _ => rfl
    drift := a.drift
    velocity := a.measurable
    background := a.velocity
    outgoing := fun i => prior_end hp i a.physical.continuity (a.packet i).cont hg (a.slice i)
    represents := hu
    bounded := hr'
    equation := a.physical.removed hp hm a.velocity a.drift a.trace a.load l u hu hd hv hs _ },
      rfl,rfl⟩

end PhysicalData
end SingleControl.Pulse.Cartesian
