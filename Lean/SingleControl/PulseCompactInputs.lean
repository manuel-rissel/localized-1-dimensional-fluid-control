module

public import SingleControl.PulseTracks

/-!
# Compactness and uniform bounds for the regular flow data
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Inputs
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

set_option maxHeartbeats 2000000

variable {E : Type} [TopologicalSpace E] {Ω : Set Plane} {T : ℝ}
  {a : E → Inputs Ω T}

structure Family (a : E → Inputs Ω T) : Prop where
  initial : Continuous (fun s => (a s).x)
  load : Continuous (fun s => (a s).F)
  drift : Continuous (fun s => (a s).B)
  body : Continuous (fun s => (a s).body)

private theorem op_track {S R : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {B : E → S →L[ℝ] R} (hb : Continuous B) :
    Tracks (fun u v => Tendsto (fun n => B (u n)) atTop (𝓝 (B v))) := Tracks.image hb

theorem Family.tracks (h : Family a) :
    Tracks (fun u v => Converges (a ∘ u) (a v)) := by
  apply ((Tracks.image h.initial).and ((Tracks.image h.load).and
    ((op_track (S := V Ω T) (R := Load Ω T) h.drift).and (Tracks.image h.body)))).mono
  exact fun _ _ h' => ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2⟩

private theorem op_bound [CompactSpace E] {S R : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {B : E → S →L[ℝ] R} (hb : Continuous B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s u, ‖B s u‖ ≤ D*‖u‖ := by
  obtain ⟨D,hd⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  exact ⟨max D 0,le_max_right _ _,fun s u => ((B s).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((hd s (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _))⟩

theorem Family.bounded [CompactSpace E] (h : Family a) :
    ∃ X₀ R : ℝ, 0 ≤ R ∧ (∀ s u, ‖(a s).B u‖ ≤ R*‖u‖) ∧
      (∀ s, ‖(a s).x‖ ≤ X₀) ∧ (∀ s, ‖(a s).F‖ ≤ X₀) := by
  refine (isCompact_univ.exists_bound_of_continuousOn h.initial.continuousOn).elim fun L hl => ?_
  refine (isCompact_univ.exists_bound_of_continuousOn h.load.continuousOn).elim fun M hm => ?_
  refine (op_bound (S := V Ω T) (R := Load Ω T) h.drift).elim fun R hr => ?_
  exact ⟨max L M,R,hr.1,hr.2,fun s => (hl s (mem_univ _)).trans (le_max_left _ _),
    fun s => (hm s (mem_univ _)).trans (le_max_right _ _)⟩

end SingleControl.Pulse.Cartesian.Inputs
