module
public import SingleControl.Theorems.Inclusions
public import SingleControl.EnergyMoments

/-! # Local saturation descends from the constant-force order-one test -/

@[expose] public noncomputable section
namespace SingleControl.Energy
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts

variable {Ω Γ : Set Plane} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem local_of_constant {dom : Domain Ω Γ} {A : Set (X Ω)}
    (h : LocallySaturating dom A) (j : X Ω →L[ℝ] B) (k : Forcing) :
    Local j (space dom j k A) := by
  have hk : space dom (identity Ω) .constant A ≤ space dom (identity Ω) k A := by
    cases k with
    | constant => exact le_rfl
    | varying => exact constant_le_varying dom _ A
  obtain ⟨z,r,hr,hm,ht⟩ := (constant_local dom A).mpr h
  refine ⟨z,r,hr,hm,?_⟩
  intro u hu hc hs hd
  obtain ⟨v,hv,he⟩ := ht u hu hc hs hd
  exact ⟨v,one_le_comap dom j k A (hk hv),he⟩

end SingleControl.Energy

namespace SingleControl.Energy.Torus
open Set FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField)
open SmoothCurlSeparation (realize_mem_lifted)
attribute [local irreducible] TorusSobolev.HasOrder

theorem local_of_constant {H : Submodule ℝ SmoothField} (h : LocallySaturating H)
    {m : ℕ} (hm : m ≤ 1) (k : Forcing) : Local m (space m k H) := by
  have hk : space 1 .constant H ≤ space 1 k H := by
    cases k with
    | constant => exact le_rfl
    | varying => exact constant_le_varying 1 H
  have hc : Local 1 (space 1 .constant H) := by rw [constant_one]; exact h
  obtain ⟨z,r,hr,hm',ht⟩ := hc
  refine ⟨z,r,hr,hm',?_⟩
  intro u hu hs
  exact (realize_mem_lifted hm _).mp (one_le_lifted hm k H (hk (ht u hu hs)))

end SingleControl.Energy.Torus
