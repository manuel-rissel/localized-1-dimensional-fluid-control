module
public import SingleControl.SignedPairing
public import SingleControl.CollarRobust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forward and reverse readings of the same robust physical program -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Separate
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}


variable {m : Cut.OutwardLift p Y} {I : Set ℝ} {ℓ ℓ' : ℝ}
  {A A' : List (Action (a₀.standard B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}


open WavePacket WavePacket.Word
variable {Q : List (Action w f Ω)} {W : List (Leg U)} {K₀ : Set ℝ}
  {M h N κ e u₀ d : ℝ} {i : Inlet.Fibre p t} {x y : Plane} {T : Plane → Prop}

theorem robust_forward (dom : Domain Ω Γ)
    (hr : CollarWave.Realizes B K₀ R h N M κ e W Q)
    (hu : u₀ ∈ K₀) (hd : d ∈ Ioc 0 (R/8)) (hx : dist x (site B i u₀ d) ≤ N*h)
    (hy : OnBranch B U i R h x {y}) (ht : PacketCut.Robust (B.W i u₀,u₀) W y κ e T) :
    Walk 1 (inlet c)ᶜ Q x (forward_waves Q x) ∧
      dist (forward_waves Q x) (site B i u₀ d) ≤ M*h ∧
      OnBranch B U i R h (forward_waves Q x) {z | T z} := by
  obtain ⟨z,hz,hz'⟩ := hr i u₀ hu d hd x hx y hy false T ht
  have he : forward_waves Q x = z := hz.finish
  rw [he]
  exact ⟨hz.mono (fun _ h => off_inlet dom c h.1),hz.ends.2.2.1,hz'⟩

theorem robust_backward (dom : Domain Ω Γ)
    (hr : CollarWave.Realizes B K₀ R h N M κ e W Q)
    (hu : u₀ ∈ K₀) (hd : d ∈ Ioc 0 (R/8)) (hx : dist x (site B i u₀ d) ≤ N*h)
    (hy : OnBranch B U i R h x {y})
    (ht : PacketCut.Robust (B.W i u₀,u₀) (PacketCut.inverse W) y κ e T) :
    Walk (-1) (inlet c)ᶜ Q.reverse x (waves Q.reverse x) ∧
      dist (waves Q.reverse x) (site B i u₀ d) ≤ M*h ∧
      OnBranch B U i R h (waves Q.reverse x) {z | T z} := by
  obtain ⟨z,hz,hz'⟩ := hr i u₀ hu d hd x hx y hy true T ht
  have he : waves Q.reverse x = z := hz.finish
  rw [he]
  exact ⟨hz.mono (fun _ h => off_inlet dom c h.1),hz.ends.2.2.1,hz'⟩

/-- Clearance may be checked separately in the modeled collars and in
the rest of the closed domain. No prescription is imposed on that split. -/
theorem combine_clear {D : Set Plane}
    (h : ∀ x ∈ C, x ∈ D → Walk (-1) (inlet c)ᶜ Q.reverse x (waves Q.reverse x))
    (h' : ∀ x ∈ C, x ∉ D → Walk (-1) (inlet c)ᶜ Q.reverse x (waves Q.reverse x)) :
    ∀ x ∈ C, ∃ y, Walk (-1) (inlet c)ᶜ Q.reverse x y :=
  fun x hx => ⟨waves Q.reverse x,Classical.byCases (h x hx) (h' x hx)⟩

end SingleControl.Signed
