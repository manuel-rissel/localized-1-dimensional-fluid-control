module
public import SingleControl.Theorems.ConstantSources

/-! # Counting exceptional torus points with stationary interactions alone -/

@[expose] public noncomputable section
namespace SingleControl.Stationary.Periodic
open Set FlowAnalysis ControlFoundations Planar.TorusCriterion
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.FourierControl (realize_B)
open PhysicalObservations (strong)
open TorusSobolev (Sobolev)
open TorusStress (admissible Convections)
open SingleControl.Counting
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {O : Set P}

theorem Mix.chart_interaction (h : Mix m A) (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (ho : Flat O) :
    Interaction (admissible ho hm A) := by
  intro u v hu hv ht h₁ h₂
  apply (periodic_mixed ho hm hu hv).mpr
  rw [LinearizedVorticityOperator.realize_mixed]
  apply h.interact hA hc _ _ (wrap_sol hu) (wrap_sol hv) _
    ((periodic_curl ho hm hu).mp h₁) ((periodic_curl ho hm hv).mp h₂)
  rw [← realize_B,(ho.rep hu).steady ho.isOpen (wrap_sol hu) ht,map_zero]
  exact A.zero_mem

theorem Mix.chart_count (h : Mix m A) (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) (ho : Flat O)
    [Module.Finite ℝ (Scalar O ⧸ admissible ho hm A)] :
    let S := exceptional O (Convections A)
    S.Finite ∧ S.ncard ≤ 2 * Module.finrank ℝ (Scalar O ⧸ admissible ho hm A) := by
  refine exceptional_bound ho.isOpen (h.chart_interaction hm hA hc ho) ?_
  intro p ρ hr hD ht
  obtain ⟨hψ,hn,hi,_⟩ := radial hr
  exact (Disk.lemma_5_1_torus ho hm hc (by linarith : 0 < ρ/2)
    (by linarith : ρ/2 < ρ) hD hψ hn hi hψ hn hi
    (fun y hy z hz => (periodic_mixed ho hm _ _).mp (ht y hy z hz))).2

/-- The count is on the quotient torus and uses its global scalar rank. -/
theorem Mix.count (h : Mix m A) (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ))))
    [Module.Finite ℝ (periodicL2 ⧸ periodicVorticities hm A)] :
    (exceptionalTorus A).Finite ∧ (exceptionalTorus A).ncard ≤
      2 * Module.finrank ℝ (periodicL2 ⧸ periodicVorticities hm A) := by
  apply Counting.count
  intro ι inst ht t hi hb
  obtain ⟨O,p,ho,hp,hpo,he⟩ := finite_chart t hi
  obtain ⟨hfin,hr⟩ := chart_rank (E := A) ho hm
  obtain ⟨hf,hq⟩ := h.chart_count hm hA hc ho
  have hsub : Set.range p ⊆ exceptional O (Convections A) := by
    rintro _ ⟨i,rfl⟩
    exact exceptional_lift (by rw [he]; exact hb i) (hpo i)
  have hh := (Set.ncard_le_ncard hsub hf).trans (hq.trans (Nat.mul_le_mul_left 2 hr))
  rw [Set.ncard_range_of_injective hp,Nat.card_eq_fintype_card,ht] at hh
  exact (Nat.not_succ_le_self _) hh

end SingleControl.Stationary.Periodic
