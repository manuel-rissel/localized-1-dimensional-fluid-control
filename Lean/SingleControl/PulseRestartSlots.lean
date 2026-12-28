module
public import SingleControl.PulseRestart
public import SingleControl.PulseSegmentBridge
public import SingleControl.PassiveTraceMesh
public import SingleControl.PassiveTraceWind

/-! # Solving the nonlinear equation along a packed schedule -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall (wallPair wall)
open SingleControl.Mesh (rate)
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse.Cartesian.SlotEnergy SingleControl.ImpulseGeneral
open SingleControl.PassiveTrace (Packet)
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {v : H1 (interior A)}
  {s : Switched.Stream} {ι : Type} [Fintype ι] {p : ι → Slot}
  {T K B h δ : ℝ} {l : VelocityInterpolation (interior A) K}
  {F : ℝ → H (interior A)} {β : ℝ → ℝ} {g : Flow} {σ : ι → ℝ → ℝ} {φ : ι → Flow}
  {D G : Load (interior A) T} {M : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
  {bg : Background (interior A) T B β F}


theorem schedule (d : History.Started Finset.univ (begins p) (ends p) δ h T)
    (ht : ∀ i, (p i).stop < T) :
    Function.Injective (ends p) ∧
    ∀ i, 0 ≤ origin (p i) (δ*h) ∧ origin (p i) (δ*h) < ends p i ∧ ends p i < T := by
  have he (i) := d.order i (Finset.mem_univ _)
  have hp := mul_pos d.gap d.step
  constructor
  · intro i j hij
    by_contra hne
    rcases d.separate i (Finset.mem_univ _) j (Finset.mem_univ _) hne with h|h <;>
      linarith [he i,he j]
  · exact fun i => ⟨d.first i (Finset.mem_univ _),
      (sub_lt_self (begins p i) hp).trans_le (he i),ht i⟩

theorem Data.slots (d : Data dom s v T F (β + ∑ i, σ i) (g + ∑ i, φ i) D M)
    (bg : Background (interior A) T B β F) (l : VelocityInterpolation (interior A) K)
    (hT : 0 < T) (ht : ∀ i, (p i).stop < T)
    (hd : History.Started Finset.univ (begins p) (ends p) δ h T)
    (hs : ∀ i, Function.support (σ i) ⊆ (p i).window)
    (hf : ∀ i, tsupport (φ i) ⊆ (p i).window)
    (q : ∀ i, Packet dom (Extension.field s.ψ) (v.val 0) B (p i) (σ i) (φ i))
    (hb : ∀ t ∈ Icc 0 T, Planar.WallData.HasTrace dom (g t) (bg.z t) (bg.D t))
    (Q : ι → Scalar (interior A) → Scalar (interior A)) (x : Scalar (interior A)) :
    ∃ w r, w 0 = x ∧
      JumpLaw T (jet dom w) (rate l D M (jet dom w)) (value dom w) (ends p) (kick dom Q r) ∧
      (∀ i, w (ends p i) = Q i (r i)) ∧
      ∀ i, Nonempty (Segment dom (p i) (δ*h) (v.val 0) (σ i) (q i).Q
        (remainder p (fun j => (q j).Q) w) (q i).L (r i - (q i).Q (p i).stop) bg) := by
  obtain ⟨hi,he⟩ := schedule hd ht
  obtain ⟨w,r,hw,hu,hr⟩ := d.evolve l hT hi he (fun i j => slot_after_previous hd) Q x
  refine ⟨w,r,hw,hu,fun i => (hr i).1,?_⟩
  intro i
  obtain ⟨_,a,y,z,R,u,_,ha,_,hsol,hz,hg⟩ := hr i
  rw [← hz]
  exact segment_of_packet bg d.harmonic d.field hd hs hf q hb ha (ht i).le hsol
    (fun t ht' => hg (Ioo_subset_Ico_self ht'))

end SingleControl.PulseRestart
