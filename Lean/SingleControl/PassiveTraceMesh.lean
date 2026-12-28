module
public import SingleControl.PassiveTracePair

/-! The velocity trace law for a finite train, including arbitrary smooth backgrounds. -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Passive
open SingleControl.AppendixWall (smooth_slice smooth_time smooth_space)
open Planar.WallData (read read_ae)
open scoped ContDiff Topology InnerProductSpace
variable {Ω Γ : Set Plane} {Y : Plane → Plane} {M : Scalar Ω →L[ℝ] H Ω}
  {V₀ : H Ω} {s : Slot} {u g : Flow} {α : ℝ → ℝ} {T t : ℝ}
open Pulse.Cylinder (clock phase)
open SingleControl.ImpulseGeneral (unitSignal Source)
open SingleControl.Calibration (signedDrift)
open SingleControl.AppendixWall (wallPair wall trace_pair)
variable {A E : Set Plane} {δ C e : ℝ} {f : Frame e}
open SingleControl.Pulse.Cartesian.SlotEnergy (Wind)
variable {dom : Domain (interior A) Γ} {V : H (interior A)}

open SingleControl.Cone.Rough (time Load)
variable {ι : Type} [Fintype ι] {p : ι → Slot} {σ : ι → ℝ → ℝ} {φ : ι → Flow} {Δ : ℝ}
  {F G : Load (interior A) T} {body : ℝ → H (interior A)}

theorem train_smooth (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hφ : ∀ i, ContDiff ℝ ∞ (Function.uncurry (φ i))) :
    ContDiff ℝ ∞ (Function.uncurry (g + ∑ i, φ i)) := by
  have he : Function.uncurry (g + ∑ i, φ i) = fun x => Function.uncurry g x + ∑ i, Function.uncurry (φ i) x := by
    ext z
    simp [Function.uncurry]
  rw [he]
  exact hg.add (ContDiff.sum fun i _ => hφ i)

/-- Only the boundary restriction of each pulse needs to vanish off its slot. -/
theorem train_trace_on_wall (hp : Packed T Δ p)
    (hs : ∀ i, ∀ t ∈ Icc 0 T, t ∉ (p i).window → EqOn (φ i t) 0 (frontier (interior A)))
    (q : ∀ i, Packet dom Y V C (p i) (σ i) (φ i))
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (he : ∀ t ∈ Icc 0 T, EqOn (u t - g t) ((∑ i, φ i) t) (frontier (interior A))) :
    ∀ᵐ t ∂time T, TracePair (active p (fun i => (q i).Q) t)
      (pulseField p (fun i => (q i).L) t)
      (fun w => wallPair (wall dom hu) t w - wallPair (wall dom hg) t w) := by
  filter_upwards [open_windows p T,ae_restrict_mem measurableSet_Icc] with t ho ht
  have hh {x : Plane} (hx : x ∈ frontier (interior A)) :
      (u t - g t) x = ∑ i, φ i t x := by
    simpa only [Finset.sum_apply] using he t ht hx
  by_cases hw : ∃ i, t ∈ (p i).window
  · obtain ⟨i,hi⟩ := hw
    rw [active_during hp hi,field_inside hp hi ho]
    refine difference dom hu hg ?_ ((q i).trace _ ((ho i).mpr hi))
    intro x hx
    rw [hh hx]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
      hs j t ht (fun h => disjoint_left.mp (hp.separated hj) h hi) hx)
  push Not at hw
  rw [active_off hw,field_outside hw ho]
  refine difference dom hu hg ?_ (zero_trace dom)
  intro x hx
  rw [hh hx]
  exact Finset.sum_eq_zero (fun i _ => hs i t ht (hw i) hx)

theorem train_trace (hp : Packed T Δ p)
    (hs : ∀ i, tsupport (φ i) ⊆ (p i).window)
    (q : ∀ i, Packet dom Y V C (p i) (σ i) (φ i))
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (he : ∀ t ∈ Icc 0 T, EqOn (u t - g t) ((∑ i, φ i) t) (frontier (interior A))) :
    ∀ᵐ t ∂time T, TracePair (active p (fun i => (q i).Q) t)
      (pulseField p (fun i => (q i).L) t)
      (fun w => wallPair (wall dom hu) t w - wallPair (wall dom hg) t w) :=
  train_trace_on_wall hp (fun i t _ ht => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs i h))]
    exact eqOn_refl _ _) q hu hg he

theorem raw_trace_on_wall (hp : Packed T Δ p) (hs : ∀ i, ∀ t ∈ Icc 0 T, t ∉ (p i).window → EqOn (φ i t) 0 (frontier (interior A)))
    (q : ∀ i, Packet dom Y V C (p i) (σ i) (φ i))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hφ : ∀ i, ContDiff ℝ ∞ (Function.uncurry (φ i)))
    (hF : BodyWall body (wallPair (wall dom (train_smooth hg hφ))) F)
    (hG : BodyWall body (wallPair (wall dom hg)) G) :
    ∀ᵐ t ∂time T, TracePair (active p (fun i => (q i).Q) t)
      (pulseField p (fun i => (q i).L) t) (fun z => F t z - G t z) := by
  have he (t) (_ : t ∈ Icc 0 T) :
      EqOn ((g + ∑ i, φ i) t - g t) ((∑ i, φ i) t) (frontier (interior A)) := by
    rw [Pi.add_apply,add_sub_cancel_left]
    exact eqOn_refl _ _
  filter_upwards [hF,hG,train_trace_on_wall hp hs q (train_smooth hg hφ) hg he] with t hf hG' ht
  intro w
  simp only [hf w,hG' w,add_sub_add_left_eq_sub]
  exact ht w

theorem raw_trace (hp : Packed T Δ p) (hs : ∀ i, tsupport (φ i) ⊆ (p i).window)
    (q : ∀ i, Packet dom Y V C (p i) (σ i) (φ i))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hφ : ∀ i, ContDiff ℝ ∞ (Function.uncurry (φ i)))
    (hF : BodyWall body (wallPair (wall dom (train_smooth hg hφ))) F)
    (hG : BodyWall body (wallPair (wall dom hg)) G) :
    ∀ᵐ t ∂time T, TracePair (active p (fun i => (q i).Q) t)
      (pulseField p (fun i => (q i).L) t) (fun z => F t z - G t z) :=
  raw_trace_on_wall hp (fun i t _ ht => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs i h))]
    exact eqOn_refl _ _) q hg hφ hF hG

end SingleControl.PassiveTrace
