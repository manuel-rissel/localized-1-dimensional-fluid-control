module
public import SingleControl.PulseSegmentBridgeSchedule
public import SingleControl.PassiveTracePacket

/-! # Recovering the physical slot data from the local evolution and passive fields -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (normalSignal physical_velocity read_sum)
open Planar.WallData (HasTrace read trace_iff)
open scoped ContDiff InnerProductSpace Topology

variable {ι : Type} [Fintype ι] {p : ι → Slot} {i : ι} {δ h T a B C : ℝ}
  {A Γ : Set Plane} {dom : Domain (interior A) Γ} {V : H1 (interior A)}
  {Y : Plane → Plane} {stream : Switched.Stream} {β : ℝ → ℝ} {σ : ι → ℝ → ℝ}
  {γ : Flow} {φ : ι → Flow} {x : Scalar (interior A)}
  {z W : ℝ → Scalar (interior A)} {D F : ℝ → H (interior A)} {u : ℝ → H1 (interior A)}

theorem signal_sum (hs : ∀ j, Function.support (σ j) ⊆ (p j).window) :
    pulseField p σ = ∑ j, σ j := by
  funext t
  rw [pulseField,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => slot_extension (hs j) t

theorem background_trace (bg : Background (interior A) T B β F)
    (hg : ContDiff ℝ ∞ (Function.uncurry γ))
    (hz : ∀ t ∈ Icc 0 T, ⇑(bg.z t) =ᵐ[volume.restrict (interior A)] γ t)
    (hd : ∀ t ∈ Icc 0 T, ⇑(bg.D t) =ᵐ[volume.restrict (interior A)] Spatial.gradient (γ t))
    (t : ℝ) (ht : t ∈ Icc 0 T) : HasTrace dom (γ t) (bg.z t) (bg.D t) := by
  have hc := AppendixWall.smooth_slice hg t
  refine ⟨γ t,hc,eqOn_refl _ _,?_⟩
  have he := Lp.ext ((hz t ht).trans (Planar.WallData.read_ae dom hc.continuous).symm)
  have he' := Lp.ext ((hd t ht).trans
    (Planar.WallData.read_ae dom (smooth_gradient hc).continuous).symm)
  rw [he,he',sub_self,sub_self]
  exact Planar.WallData.zero_dirichlet

/-- On the entire sampling interval the actual fields of the global train
reduce to one drift pulse and one independently prescribed wall pulse.
No condition on the passive packet at its end time is needed. -/
theorem segment_of_packet (bg : Background (interior A) T B β F)
    (hc : curlJet (interior A) V.val = 0)
    (hv : ⇑(V.val 0) =ᵐ[volume.restrict (interior A)]
      fun x => vector (Extension.field stream.ψ x))
    (d : History.Started Finset.univ (begins p) (ends p) δ h T)
    (hs : ∀ j, Function.support (σ j) ⊆ (p j).window)
    (hf : ∀ j, tsupport (φ j) ⊆ (p j).window)
    (q : ∀ j, PassiveTrace.Packet dom Y (V.val 0) C (p j) (σ j) (φ j))
    (hb : ∀ t ∈ Icc 0 T, HasTrace dom (γ t) (bg.z t) (bg.D t))
    (ha : a ≤ origin (p i) (δ*h)) (ht : (p i).stop ≤ T)
    (r : Planar.WallData.Solution dom 1 ((p i).stop-a) (fun t => F (a+t))
      (normalSignal dom stream (fun t => (β + ∑ j, σ j) (a+t)))
      (fun t => (γ + ∑ j, φ j) (a+t)) x z D u)
    (hw : ∀ t ∈ Ioo a (p i).stop, W t = z (t-a)) :
    Nonempty (Segment dom (p i) (δ*h) (V.val 0) (σ i) (q i).Q
      (remainder p (fun j => (q j).Q) W) (q i).L (z ((p i).stop-a) - (q i).Q (p i).stop) bg) := by
  have hf' (j) : Function.support (φ j) ⊆ (p j).window :=
    (subset_tsupport _).trans (hf j)
  refine segment_of_solution (γ := γ) (φ := φ i) (α := β + ∑ j, σ j)
    (g := γ + ∑ j, φ j) bg hc hv ha (mul_pos d.gap d.step).le r ?_ ?_ ?_ ?_
    (slot_remainder d ha (q i).passive hw)
  · intro t ht'
    rw [Pi.add_apply,slot_sum d hs ht']
  · intro t ht'
    rw [Pi.add_apply,slot_sum d hf' ht',slot_extension (hf' i)]
    exact eqOn_refl _ _
  · exact fun t ht' => hb t ⟨(d.first i (Finset.mem_univ _)).trans ht'.1,ht'.2.trans ht⟩
  · exact (ae_restrict_mem (show MeasurableSet (Flux.times (p i).stop (p i).r)
      from measurableSet_Icc)).mono (fun t h => (q i).trace t h)

end SingleControl.ImpulseGeneral
