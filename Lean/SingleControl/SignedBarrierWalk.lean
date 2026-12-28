module
public import SingleControl.SignedBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Noncontact for entire backward words and finite probe lists -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


variable {V D : Set Plane} {w : Wall L U} {P : Coeff I}

theorem Barrier.waves (hB : Barrier Ω V D) (dom : Domain Ω Γ)
    (hreg : interior (closure Ω) = Ω) {Z : List (Action w f Ω)}
    (hw : ∀ v ∈ Z, ∀ z ∈ frontier Ω, z ∈ V → v.g.ψ z = 0) (hx : x ∉ D)
    (hs : sweep V Z x) : sweep Dᶜ Z x := by
  induction Z generalizing x with
  | nil => exact hx
  | cons v Z ih =>
    have he := hB.leg dom hreg (s := v.g) v.flow (hw v List.mem_cons_self) hx
      (T := -1) hs.1
    have hm := he _ (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at hm
    exact ⟨he,ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) hm hs.2⟩

theorem Barrier.probes (hB : Barrier Ω V D) (dom : Domain Ω Γ)
    (hreg : interior (closure Ω) = Ω)
    (hw : ∀ l ∈ P, ∀ z ∈ frontier Ω, z ∈ V → (stream dom p l.1).ψ z = 0)
    (hx : x ∉ D) (hs : CollarWave.traces dom p h V P x) :
    CollarWave.traces dom p h Dᶜ P x := by
  induction P generalizing x with
  | nil => exact hx
  | cons v P ih =>
    obtain ⟨l,r⟩ := v
    have he := hB.leg dom hreg (s := stream dom p l) (motion dom p l)
      (hw _ List.mem_cons_self) hx (T := r*h) hs.1
    have hm := he _ (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at hm
    exact ⟨he,ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) hm hs.2⟩

/-- Cover the two types of input particles simultaneously. For an interior
particle the barrier is the wall. For a wall particle the barrier is the
inlet away from its endpoints. -/
theorem Barrier.finish (hB : Barrier Ω V D) (dom : Domain Ω Γ)
    (hreg : interior (closure Ω) = Ω) (hi : inlet c ⊆ D)
    {Z : List (Action w f Ω)}
    (hw : ∀ v ∈ Z, ∀ z ∈ frontier Ω, z ∈ V → v.g.ψ z = 0)
    (hp : ∀ l ∈ P, ∀ z ∈ frontier Ω, z ∈ V → (stream dom p l.1).ψ z = 0)
    (hx : x ∉ D) (hs : Walk (-1) V Z x y) (ht : CollarWave.traces dom p h V P y) :
    Walk (-1) (inlet c)ᶜ Z x y ∧ CollarWave.traces dom p h (inlet c)ᶜ P y := by
  have he := walk_of_sweep (hB.waves dom hreg hw hx (sweep_of_walk hs))
  rw [show Signed.waves Z x = y from hs.finish] at he
  exact ⟨he.mono (compl_subset_compl.mpr hi),
    traces_mono (hB.probes dom hreg hp he.ends.2 ht) (compl_subset_compl.mpr hi)⟩

end SingleControl.Signed
