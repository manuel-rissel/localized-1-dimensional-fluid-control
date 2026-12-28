module
public import SingleControl.PulseSegmentBridgeSolution
import Mathlib.Tactic.Linarith

/-! # Isolation on the slot and the whole preceding sampling interval -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.AppendixWall (normalSignal physical_velocity read_sum)
open Planar.WallData (HasTrace read trace_iff)
open scoped ContDiff InnerProductSpace Topology

variable {ι : Type} [Fintype ι] {p : ι → Slot} {i j : ι} {δ h T t a : ℝ}
  {Ω : Set Plane} {Q : ι → ℝ → Scalar Ω}
  {W z : ℝ → Scalar Ω} {P : ℝ → H Ω}
  {E : Type} [AddCommMonoid E] {ψ : ι → ℝ → E}

theorem slot_after_previous (d : History.Started Finset.univ (begins p) (ends p) δ h T)
    (he : (p j).stop < (p i).stop) : (p j).stop ≤ origin (p i) (δ*h) := by
  have hj : j ≠ i := fun h => he.ne (by rw [h])
  have hp := mul_pos d.gap d.step
  rcases d.separate j (Finset.mem_univ _) i (Finset.mem_univ _) hj with hs|hs
  · exact le_sub_iff_add_le.mpr hs
  · change (p i).stop + δ*h ≤ (p j).stop - (p j).r^2 at hs
    linarith [sq_nonneg (p j).r]

theorem slot_isolated (d : History.Started Finset.univ (begins p) (ends p) δ h T)
    (ht : t ∈ Icc (origin (p i) (δ*h)) (p i).stop) (hj : j ≠ i) : t ∉ (p j).window := by
  intro hm
  have hp := mul_pos d.gap d.step
  rcases d.separate j (Finset.mem_univ _) i (Finset.mem_univ _) hj with hs|hs
  · exact hm.2.not_ge ((le_sub_iff_add_le.mpr hs).trans ht.1)
  · exact hm.1.not_ge (ht.2.trans ((le_add_of_nonneg_right hp.le).trans hs))

omit [Fintype ι] in
theorem slot_extension (hs : Function.support (ψ i) ⊆ (p i).window) (t : ℝ) :
    SlotEnergy.extend (p i) (ψ i) t = ψ i t := by
  unfold SlotEnergy.extend
  by_cases ht : t ∈ Flux.times (p i).stop (p i).r
  · exact indicator_of_mem ht _
  rw [indicator_of_notMem ht]
  exact (Function.notMem_support.mp (fun hh => ht (Ioo_subset_Icc_self (hs hh)))).symm

theorem slot_sum (d : History.Started Finset.univ (begins p) (ends p) δ h T)
    (hs : ∀ k, Function.support (ψ k) ⊆ (p k).window)
    (ht : t ∈ Icc (origin (p i) (δ*h)) (p i).stop) : (∑ j, ψ j) t = ψ i t := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  exact fun j _ hj => Function.notMem_support.mp (fun hh => slot_isolated d ht hj (hs j hh))

/-- The open active interval and closed extension give the same subtraction
before the end, since the passive field has zero initial data. -/
theorem slot_remainder (d : History.Started Finset.univ (begins p) (ends p) δ h T)
    (ha : a ≤ origin (p i) (δ*h)) (hq : PassiveFlux (p i) (Q i) P)
    (hw : ∀ t ∈ Ioo a (p i).stop, W t = z (t-a))
    (t : ℝ) (ht : t ∈ Ioo (origin (p i) (δ*h)) (p i).stop) :
    remainder p Q W t = z (t-a) - SlotEnergy.extend (p i) (Q i) t := by
  rw [remainder,hw t ⟨ha.trans_lt ht.1,ht.2⟩,active,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · by_cases hi : (p i).stop - (p i).r^2 < t
    · have hu : t ∈ (p i).window := ⟨hi,ht.2⟩
      rw [indicator_of_mem hu,SlotEnergy.extend,Flux.times,
        indicator_of_mem (Ioo_subset_Icc_self hu)]
    rw [indicator_of_notMem (fun hh => hi hh.1),extend_before hq (not_lt.mp hi)]
  exact fun j _ hj => indicator_of_notMem (slot_isolated d (Ioo_subset_Icc_self ht) hj) _

end SingleControl.ImpulseGeneral
