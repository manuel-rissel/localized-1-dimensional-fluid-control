module
public import SingleControl.JointWallNegative

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The physical negative signal and its terminal comparison -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {u : Cut.OutwardLift m Y} {ℓ δ : ℝ}


theorem negative_piece (hβ : Control d d β) (hℓ : 0 < ℓ) (hδ : 0 < δ) (hδb : δ ≤ b)
    (hbd : b ≤ d)
    (hz : Pulse.primitive β d = Pulse.primitive (Cut.signal ℓ b δ) d)
    (hp : ∀ t, |Pulse.primitive β t - Pulse.primitive (Cut.signal ℓ b δ) t| < η) :
    Piece 0 d (-ℓ) (ℓ+η) β := by
  have hi := hβ.support
  rw [sub_self] at hi
  refine ⟨hβ.smooth,hβ.compact,hi,hz.trans (Cut.signal_after ℓ hδ hδb hbd),?_⟩
  intro t _
  have hc := Cut.signal_primitive hℓ.le hδ hδb t
  have hb : |Pulse.primitive (Cut.signal ℓ b δ) t| ≤ ℓ :=
    abs_le.mpr ⟨hc.1,hc.2.trans hℓ.le⟩
  have hi' := (abs_add_le _ _).trans (add_le_add (hp t).le hb)
  rwa [sub_add_cancel,add_comm η ℓ] at hi'

theorem cut_reads (hℓ : 0 < ℓ) (hd : 0 < d)
    {P : Set (Data Ω d)} (hc : Cut.StrongCut dom u 1 ℓ hℓ d b δ ε P)
    (p : Data Ω d) (hp : p ∈ P) :
    ∃ q z, Gap 1 d (⇑p.2) p.1 q ∧ Reads dom Y p.1 p.2 (Cut.signal ℓ b δ)
        (0 : Signals c d) z ∧
      ‖z-(Cut.last u.flow dom.isOpen ℓ hℓ.le).operator dom.isOpen q‖ < ε := by
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨v,U,hv⟩ := (hc p hp M l).1
  obtain ⟨q,hq⟩ := gap_exists dom zero_lt_one hd (Lp.memLp p.2) p.1
  obtain ⟨z,hz,hz'⟩ := (hc p hp M l).2 v U hv q hq
  refine ⟨q,z,hq,⟨M,l,v,U,?_,hz⟩,hz'⟩
  rw [map_zero]
  exact hv

end SingleControl.JointWall
