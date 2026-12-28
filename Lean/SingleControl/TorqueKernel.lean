module
public import SingleControl.EnergyTable
public import Planar.AngularExample.Explicit

/-! # The missing angular coordinate in both topologies -/
@[expose] public noncomputable section
namespace SingleControl.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample Dependency TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {a : ℝ} {z o : Plane} {w : X Ω}

open Energy

theorem generated_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (dom : Domain Ω Γ) (j : X Ω →L[ℝ] V) (k : Forcing) (W : Set (X Ω)) :
    generated dom W ≤ (space dom j k W).comap j.toLinearMap := by
  obtain ⟨hi,hc,hs⟩ := admissible_space dom j k W
  exact Returns.minimal (hc.preimage j.continuous) (fun _ h => hi _ h) hs.pull

theorem energy_kernel (ho : diskAt Ω o) (hs : LocallySaturating dom {w})
    (hc : circulation w = 0) (hm : moment o w = 0) (k : Forcing) :
    space dom (energy Ω) k {w} = (angular dom).ker := by
  obtain ⟨z,r,hr,hd,h⟩ := hs
  have hl : Local (energy Ω) (space dom (energy Ω) k {w}) := by
    refine ⟨z,r,hr,hd,fun u h₁ h₂ h₃ h₄ => ?_⟩
    obtain ⟨x,hx,he⟩ := h u h₁ h₂ h₃ h₄
    exact ⟨x,generated_le dom _ k _ hx,he⟩
  ext x
  rw [(table_zero dom _ _).mp hl]
  constructor
  · exact fun hx => hx o ho (by rintro _ rfl; exact (angular_eq dom ho hc).trans hm)
  · exact fun hx _ _ _ => hx

theorem strong_kernel (ho : diskAt Ω o) (hs : LocallySaturating dom {w})
    (hc : circulation w = 0) (hm : moment o w = 0) (k : Forcing) :
    space dom (identity Ω) k {w} = (observe dom mass).ker ⊓ (observe dom (inertia o)).ker := by
  ext x
  change x ∈ _ ↔ observe dom mass x = 0 ∧ observe dom (inertia o) x = 0
  rw [mass_identity,inertia_identity]
  refine ⟨fun hx => ⟨zero_circulation (by rintro _ rfl; exact hc) hx,
    balanced hx o ho (by rintro _ rfl; exact hm)⟩,fun hx => ?_⟩
  exact generated_le dom (identity Ω) k {w} ((mem_generated_iff ho hs hc hm _).mpr hx)

end SingleControl.Torque

