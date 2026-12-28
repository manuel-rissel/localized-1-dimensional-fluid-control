module
public import SingleControl.PassiveTraceLoads
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Choosing a smooth lift with the same slot as the prescribed wall values -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy (Wind)
open scoped ContDiff Topology

variable {A E Γ : Set Plane} {Y : Plane → Plane} {V : H (interior A)}
  {s : Slot} {u g : Flow} {α : ℝ → ℝ} {δ C e : ℝ} {f : Frame e}

/-- Time support of the wall values, restricted to the times of interest.
No support property of the off-wall extension enters the definition. -/
def wallTimes (I : Set ℝ) (A : Set Plane) (g : Flow) :=
  closure {t ∈ I | ∃ x ∈ frontier A, g t x ≠ 0}

theorem wallTimes_off (tube : Tube f A E δ) {I : Set ℝ}
    (hs : wallTimes I A g ⊆ s.window) :
    ∀ t ∈ I, t ∉ s.window → EqOn (g t) 0 (frontier (interior A)) := by
  intro t ht hn x hx
  rw [tube.wall_interior] at hx
  exact not_ne_iff.mp (fun h => hn (hs (subset_closure ⟨ht,x,hx,h⟩)))

/-- Cutting off the ambient representative in time preserves all wall values. -/
theorem supported_lift {I : Set ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hs : wallTimes I A g ⊆ s.window) :
    ∃ v : Flow, ContDiff ℝ ∞ (Function.uncurry v) ∧ tsupport v ⊆ s.window ∧
      ∀ t ∈ I, EqOn (v t) (g t) (frontier A) := by
  have ho : IsOpen s.window := isOpen_Ioo
  obtain ⟨U,hU,hi,hc⟩ := normal_exists_closure_subset
    (show IsClosed (wallTimes I A g) from isClosed_closure) ho hs
  obtain ⟨χ,hχ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU
    (show IsClosed (wallTimes I A g) from isClosed_closure) hi
  refine ⟨fun t x => χ t * g t x,(hχ.comp contDiff_fst).mul hg,?_,?_⟩
  · refine (closure_mono ?_).trans hc
    intro t ht
    rw [← he]
    intro h
    apply ht
    funext x
    exact (congrArg (· * g t x) h).trans (zero_mul _)
  · intro t ht x hx
    change χ t * g t x = g t x
    by_cases h : g t x = 0
    · simp [h]
    rw [(h₁ t).mp (subset_closure ⟨ht,x,hx,h⟩),one_mul]

variable {dom : Domain (interior A) Γ}

/-- The packet does not depend on the choice of extension off the wall. -/
def Packet.change_lift (q : Packet dom Y V C s α g) (tube : Tube f A E δ)
    (he : ∀ t ∈ Flux.times s.stop s.r, EqOn (g t) (u t) (frontier A)) :
    Packet dom Y V C s α u where
  Q := q.Q
  L := q.L
  flow := q.flow
  path := q.path
  cont_Q := q.cont_Q
  cont_L := q.cont_L
  represents := q.represents
  gradient := q.gradient
  wall t ht := (q.wall t ht).trans (he t ht)
  trace t ht := by
    obtain ⟨z,hz,hzg,hd⟩ := q.trace t ht
    refine ⟨z,hz,hzg.trans ?_,hd⟩
    rw [tube.wall_interior]
    exact he t ht
  passive := q.passive

/-- Only the prescribed trace has to be supported inside the slot. -/
theorem of_wall (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hv : Wind V) (hY : ContDiff ℝ ∞ Y)
    (hy : ⇑V =ᵐ[volume.restrict (interior A)] fun x => vector (Y x))
    (ha : ContDiff ℝ ∞ α) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hs : wallTimes (Flux.times s.stop s.r) A g ⊆ s.window)
    (hα : ∀ t ∈ Flux.times s.stop s.r, |α t| ≤ C/s.r)
    (hw : ∀ t ∈ Flux.times s.stop s.r, ∀ y ∈ frontier A, |g t y| ≤ C/s.r) :
    Nonempty (Packet dom Y V C s α g) := by
  obtain ⟨v,hv',he,h⟩ := supported_lift hg hs
  obtain ⟨q⟩ := of_wind tube dom hv hY hy ha hv' he hα
    (fun t ht y hy => by rw [h t ht hy]; exact hw t ht y hy)
  exact ⟨q.change_lift tube h⟩

end SingleControl.PassiveTrace
