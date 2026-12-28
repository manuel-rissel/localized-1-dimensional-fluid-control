module
public import SingleControl.ForceFloorMinimax
public import SingleControl.ArcChoice
public import SingleControl.DensityChoice

/-! # Forces near the terminal time

One sequence, chosen before either spatial profile and before the initial
velocity, amplitude, background force and target, gives both squared-norm
limits in Section 12 and the sharp minimax curl from rest. The velocities
are characterized by the original physical equations. Inputs range over
all smooth compactly supported amplitudes, without a mean restriction.
-/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open Planar.ArcControl
variable {R : ℝ}

/-- The fixed-data limit is simultaneous for the H¹ and curl norms.
Both minimax statements use all forces in the closed L² ball. -/
def Conclusion (ν R : ℝ) (f : ℕ → Loads Ω T) (S : Response Ω T) : Prop :=
  Increase ν R S f ∧
  risk R S (fun y => ‖curl Ω y‖) = ENNReal.ofReal (R / Real.sqrt (2*ν)) ∧
  ENNReal.ofReal (R / Real.sqrt (2*ν)) ≤ risk R S (fun y => ‖y‖)

/-- The single interior field may be any fixed L² profile, in particular
the field of the bounded-domain theorem. For the wall, both components
share the original single amplitude, with vorticity trace equal to the
inlet density. The same sequence works for every such choice. -/
theorem forces_near_terminal_time (dom : Domain Ω Γ)
    (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R) :
    ∃ f : ℕ → Loads Ω T,
      (∀ n, loadNorm (f n) = R) ∧
      (∀ t < T, ∀ᶠ n in atTop, ∀ r ≤ t, (f n).val r = 0) ∧
      (∀ W : H Ω, ∃ S : Response Ω T, IsInterior W ν S ∧ Conclusion ν R f S) ∧
      (∀ (c : Arcs Ω Γ) (p : Densities c), ∃ S : Response Ω T,
        IsWall p ν S ∧ Conclusion ν R f S) := by
  obtain ⟨L⟩ := series dom hν hT
  let f n := (L.P n).load R
  have hf (n : ℕ) : loadNorm (f n) = R := (L.P n).load_norm dom hν hR
  refine ⟨f,hf,?_,?_,?_⟩
  · intro t ht
    filter_upwards [L.short.eventually (gt_mem_nhds (sub_pos.mpr ht))] with n hn
    intro r hr
    apply (L.P n).force_zero
    unfold Pulse.start
    linarith
  · intro W
    obtain ⟨c⟩ := Wall.choose_arcs dom
    obtain ⟨p⟩ := Wall.choose_densities c
    obtain ⟨S,hS⟩ := interior_response dom hν hT p W
    have hi := hS.increase dom p hν hT L R
    exact ⟨S,hS,hi,minimax dom hν hT hR hf (hS.at_rest p) hi⟩
  · intro c p
    obtain ⟨S,hS⟩ := wall_response dom hν hT p
    have hi := hS.increase dom hν hT L R
    exact ⟨S,hS,hi,minimax dom hν hT hR hf hS.at_rest hi⟩

end SingleControl.ForceFloor
