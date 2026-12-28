module
public import SingleControl.PhaseLimit

/-! # Transport of intermediate Euler phases in the bounded domain -/

@[expose] public noncomputable section
namespace SingleControl.Phases
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open SingleControl.OrbitDifference
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {Y P : Motion Ω} {s t c h a S ε : ℝ}
  {E : Submodule ℝ (X Ω)}

theorem jet_difference (dom : Domain Ω Γ) (Y : Motion Ω) (S t : ℝ) :
    jet dom Y 0 t - jet dom Y S t = S • tangent dom Y t := by
  rw [jet,jet,add_sub_add_left_eq_sub,← sub_smul,sub_zero,sub_sub_cancel]

theorem terminal_tangent (hr : Rich dom Y S) (hy : Energy.Along dom E Y 0 S)
    (hp : Preserves dom Y S E) (hS : 0 < S) (hclosed : IsClosed (E : Set (X Ω)))
    (h₀ : state dom (Y.q 0) ∈ E) (h₁ : state dom (Y.q S) ∈ E) :
    tangent dom Y S ∈ E := by
  have hz := left_mem_Icc.mpr hS.le
  have h := transport_jet hr hy hp hz hz hclosed
  rw [jet,jet,sub_zero,sub_self,zero_smul,add_zero] at h
  have hi := hp 0 hz _ h₀ _ (response hr hz _)
  have hh := E.sub_mem (E.add_mem h hi) h₁
  rw [sub_add_cancel,add_sub_cancel_left] at hh
  simpa only [inv_smul_smul₀ hS.ne'] using E.smul_mem S⁻¹ hh

theorem carried (hr : Rich dom Y S) (hy : Energy.Along dom E Y 0 S)
    (hp : Preserves dom Y S E) (hS : 0 < S) (hclosed : IsClosed (E : Set (X Ω)))
    (hs : s ∈ Icc 0 S) :
    tangent dom Y S - evolution hr hs (tangent dom Y s) ∈ E ∧
      jet dom Y s S - evolution hr hs (state dom (Y.q s)) ∈ E := by
  have h₀ := transport_jet hr hy hp hs (left_mem_Icc.mpr hS.le) hclosed
  have h₁ := transport_jet hr hy hp hs (right_mem_Icc.mpr hS.le) hclosed
  have hd := E.sub_mem h₀ h₁
  rw [sub_sub_sub_comm,← map_sub,jet_difference,jet_difference,map_smul,← smul_sub] at hd
  refine ⟨?_,?_⟩
  · simpa only [inv_smul_smul₀ hS.ne'] using E.smul_mem S⁻¹ hd
  have h := transport_jet hr hy hp hs hs hclosed
  simpa only [jet,sub_self,zero_smul,add_zero] using h

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : X Ω →L[ℝ] V}
  {A : Submodule ℝ V} {k : Energy.Forcing}

/-- The phase itself need not belong to the closed space. Both its
terminal image and that of its time derivative do. -/
theorem bounded (hS : 0 < S) (hy : Energy.Path dom Y S) (hk : Energy.Tests k dom Y S)
    (ha : IsClosed (A : Set V)) (h : Energy.Stable dom j k A)
    (h₀ : j (state dom (Y.q 0)) ∈ A) (h₁ : j (state dom (Y.q S)) ∈ A)
    (hf : ∀ t ∈ Icc 0 S, j (Energy.drive dom Y t) ∈ A) (hs : s ∈ Icc 0 S) :
    j (tangent dom Y S) ∈ A ∧
    j (evolution hy.rich hs (tangent dom Y s)) ∈ A ∧
    j (evolution hy.rich hs (state dom (Y.q s))) ∈ A := by
  let E := A.comap j.toLinearMap
  have hc : IsClosed (E : Set (X Ω)) := ha.preimage j.continuous
  have hp : Preserves dom Y S E := by
    intro t ht v hv w hw
    rw [← (graph hy.rich ht).mp hw]
    exact h S hS Y hy hk h₀ h₁ hf t ht _ _ (subset_closure ⟨v,rfl⟩) hv
  have hh := hy.along (E := E) hS hf
  have he := terminal_tangent hy.rich hh hp hS hc h₀ h₁
  obtain ⟨hd,hu⟩ := carried hy.rich hh hp hS hc hs
  have hj : jet dom Y s S ∈ E := E.add_mem h₁ (E.smul_mem _ he)
  refine ⟨he,?_,?_⟩
  · have hd' := E.sub_mem he hd
    rw [sub_sub_cancel] at hd'
    exact hd'
  · have hu' := E.sub_mem hj hu
    rw [sub_sub_cancel] at hu'
    exact hu'

end SingleControl.Phases
