module
public import SingleControl.EnergyPropagator
public import SingleControl.EnergyTorus

/-! # Inclusions of the return spaces in Definition 4.1

Minimality in each topology suffices. For the topology change the inverse
image inherits the entire chosen rule, including time-dependent forcing.
No local saturation hypothesis is used.
-/

@[expose] public noncomputable section
namespace SingleControl.Energy
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts

variable {Ω Γ : Set Plane} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem constant_le_varying (dom : Domain Ω Γ) (j : X Ω →L[ℝ] B) (A : Set (X Ω)) :
    space dom j .constant A ≤ space dom j .varying A := by
  obtain ⟨h₀,hc,hs⟩ := admissible_space dom j .varying A
  refine minimal ⟨h₀,hc,?_⟩
  intro S hS Y h _
  exact hs S hS Y h (.inl rfl)

theorem one_le_comap (dom : Domain Ω Γ) (j : X Ω →L[ℝ] B) (k : Forcing) (A : Set (X Ω)) :
    space dom (identity Ω) k A ≤ (space dom j k A).comap j.toLinearMap := by
  obtain ⟨h₀,hc,hs⟩ := admissible_space dom j k A
  refine minimal ⟨h₀,hc.preimage j.continuous,?_⟩
  intro S hS Y hy ht h₁ h₂ hf s hn x y hxy hx
  obtain rfl := (graph_one hy hn x y).mp hxy
  exact hs S hS Y hy ht h₁ h₂ hf s hn _ _ (subset_closure ⟨x,rfl⟩) hx

/-- Both horizontal and both vertical inclusions in the bounded domain. -/
theorem return_inclusions (dom : Domain Ω Γ) (A : Set (X Ω)) :
    space dom (identity Ω) .constant A ≤ space dom (identity Ω) .varying A ∧
    space dom (energy Ω) .constant A ≤ space dom (energy Ω) .varying A ∧
    ∀ k : Forcing, space dom (identity Ω) k A ≤
      (space dom (energy Ω) k A).comap (energy Ω).toLinearMap :=
  ⟨constant_le_varying dom _ A, constant_le_varying dom _ A, fun k =>
    one_le_comap dom _ k A⟩

end SingleControl.Energy

namespace SingleControl.Energy.Torus
open Set FlowAnalysis ControlFoundations
open RealSmoothSobolev (SmoothField realize)
open PhysicalSobolevLowering (lowerNat lowerNat_realize)
open SmoothCurlSeparation (lifted mem_lifted realize_mem_lifted closed_lifted)
attribute [local irreducible] TorusSobolev.HasOrder

theorem constant_le_varying (m : ℕ) (H : Submodule ℝ SmoothField) :
    space m .constant H ≤ space m .varying H := by
  obtain ⟨h₀,hc,hs⟩ := admissible_space m .varying H
  refine minimal ⟨h₀,hc,?_⟩
  intro S hS Y F h
  exact hs S hS Y F ⟨h.motion,h.mean,h.force,h.smoothForce,h.continuous,.inl rfl⟩

private theorem stable_lift {m : ℕ} (hm : m ≤ 1) {k : Forcing}
    {E : Submodule ℝ (TorusSobolev.Sobolev (m:ℝ))} (hs : Stable m k E) :
    Stable 1 k (lifted E hm) := by
  intro S hS Y F h h₁ h₂ hf s hn x y hxy hx
  exact (mem_lifted hm y).mpr (hs S hS Y F h ((realize_mem_lifted hm _).mp h₁)
    ((realize_mem_lifted hm _).mp h₂) (fun t ht => (realize_mem_lifted hm _).mp (hf t ht))
    s hn _ _ (pull_graph hm hxy) ((mem_lifted hm x).mp hx))

private theorem le_comap_lift {m : ℕ} (hm : m ≤ 1)
    {E : Submodule ℝ (TorusSobolev.Sobolev (m:ℝ))}
    {H : Submodule ℝ SmoothField} (h : H ≤ E.comap (realize m)) :
    H ≤ (lifted E hm).comap (realize 1) := by
  intro x hx
  rw [Submodule.mem_comap,realize_mem_lifted]
  exact h hx

theorem one_le_lifted {m : ℕ} (hm : m ≤ 1) (k : Forcing) (H : Submodule ℝ SmoothField) :
    space 1 k H ≤ lifted (space m k H) hm := by
  obtain ⟨h₀,hc,hs⟩ := admissible_space m k H
  exact minimal ⟨le_comap_lift hm h₀,closed_lifted hc hm,stable_lift hm hs⟩

/-- Both horizontal and both vertical inclusions on the torus. -/
theorem return_inclusions (H : Submodule ℝ SmoothField) :
    space 1 .constant H ≤ space 1 .varying H ∧
    space 0 .constant H ≤ space 0 .varying H ∧
    ∀ k : Forcing, space 1 k H ≤ lifted (space 0 k H) (Nat.zero_le 1) :=
  ⟨constant_le_varying 1 H,constant_le_varying 0 H,
    fun k => one_le_lifted (Nat.zero_le 1) k H⟩

end SingleControl.Energy.Torus
