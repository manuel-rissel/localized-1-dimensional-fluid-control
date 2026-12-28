module
public import SingleControl.Theorems.StationarySupportLower
public import SingleControl.Theorems.StationarySupportPeriodic

/-! # Both geometries of Theorem 4.2 by stationary support transport

The rank and lower bounds use only the stationary part of the interaction
rule. The upper bounds are conservation laws for the generated spaces.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.StationarySupport
open Set LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution
open SingleControl.Energy (Local space BalancedZero admissible_space)
open scoped Topology

/-- The two bounded-domain entries, for each forcing rule. -/
theorem theorem_4_2_bounded {Ω Γ : Set Plane} (dom : Domain Ω Γ)
    {ι : Type} {w : ι → X Ω} (hw : FixedWall.Profiles w) (kind : Energy.Forcing) :
    let H := range w
    (Local (energy Ω) (space dom (energy Ω) kind H) ↔
      ∀ x, x ∈ space dom (energy Ω) kind H ↔ BalancedZero dom H x) ∧
    (Local (Energy.identity Ω) (space dom (Energy.identity Ω) kind H) ↔
      ∀ v, v ∈ space dom (Energy.identity Ω) kind H ↔
        circulation v = 0 ∧ BalancedZero dom H (energy Ω v)) := by
  intro H
  have hz : ∀ u ∈ H, circulation u = 0 := by
    rintro _ ⟨i,rfl⟩
    exact (hw.tests dom i).2
  obtain ⟨h₀,hc₀,hs₀⟩ := admissible_space dom (energy Ω) kind H
  obtain ⟨h₁,hc₁,hs₁⟩ := admissible_space dom (Energy.identity Ω) kind H
  refine ⟨⟨fun hl x => ⟨Energy.balanced_zero,
    lower_zero (Stationary.mix_of_stable hs₀) hc₀ hl h₀⟩,?_⟩,⟨?_,?_⟩⟩
  · intro he
    apply Energy.local_of_lower_bound dom
    intro v hv h
    exact (he _).mpr (fun o ho _ => (Energy.angular_eq dom ho hv).trans (h o ho))
  · intro hl v
    refine ⟨fun hv => ⟨Energy.zero_circulation hz hv,?_⟩,fun hv => ?_⟩
    · exact (Energy.balance_iff dom hz (Energy.zero_circulation hz hv)).mp (Energy.balanced hv)
    exact lower_one (Stationary.mix_of_stable hs₁) hc₁ hl h₁ hz hv.1
      ((Energy.balance_iff dom hz hv.1).mpr hv.2)
  intro he
  apply Energy.local_of_lower_bound dom
  intro v hv h
  exact (he _).mpr ⟨hv,fun o ho _ => (Energy.angular_eq dom ho hv).trans (h o ho)⟩

open FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (strong mem_strong_iff)
attribute [local irreducible] TorusSobolev.HasOrder

/-- The two periodic entries, for each forcing rule. -/
theorem theorem_4_2_torus {ι : Type} (g : ι → SmoothField)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (m : ℕ) (hm : m ≤ 1) (k : Energy.Forcing) :
    Energy.Torus.Local m (Energy.Torus.space m k (spanFamily g)) ↔
      Energy.Torus.space m k (spanFamily g) = (strong m).topologicalClosure := by
  have hH : spanFamily g ≤ (strong m).comap (realize m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_strong_iff m _).mpr ⟨g i,hg i,hz i,rfl⟩
  have hA := Energy.Torus.le_phase (k := k) hH
  obtain ⟨_,hc,hs⟩ := Energy.Torus.admissible_space m k (spanFamily g)
  constructor
  · intro hl
    exact (torus hm hA hc (Stationary.Periodic.mix_of_stable hA hs) hl).2.2.2.2.2
  intro he
  rw [he]
  exact ⟨0,1/4,by norm_num,by norm_num,fun u hu _ => (strong m).le_topologicalClosure
    ((mem_strong_iff _ _).mpr ⟨B u,B_sol u,B_mean hu,rfl⟩)⟩

end SingleControl.Theorems.StationarySupport
