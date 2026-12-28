module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusFlowCharts
public import FlowAnalysis.PeriodicFlowJoint
public import FlowAnalysis.SmoothFlowWords

@[expose] public section

/-!
# Actual finite visiting and return schedules for projected localized fields

All autonomous flows are constructed from the physical source fields. The
concrete quotient charts transfer their proved regularity and time derivatives
to the checked accessibility theorem. Thus neither flow existence
nor local accessibility is an input to the finite visiting conclusion.
-/

noncomputable section

namespace FlowAnalysis.ProjectedFlowAccessibility

open Set Filter TorusFourier LocalTorusForcing PeriodicForwardFlow PeriodicFlowTorus
open TorusFlowCharts
open scoped Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Plane := ℝ × ℝ

theorem coordinateFlow_contDiffAt {I : Type*} (Z : I → Field) (q : Torus) (i : I) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (FlowAccessibility.coordinateFlow (chart q) (fun j => torusFlowHomeomorph (Z j)) i)
      (0, chart q q) :=
  (PeriodicFlowJoint.flow_contDiff (Z i)).contDiffAt.congr_of_eventuallyEq
    (coordinateFlow_eventually Z q i)

def family {ω : Set Torus} (s : LocalizedProjectedSpanning.Source ω) : ℝ → Torus ≃ₜ Torus :=
  torusFlowHomeomorph (projectedField s)

theorem family_zero {ω : Set Torus} (s : LocalizedProjectedSpanning.Source ω) :
    family s 0 = Homeomorph.refl Torus := torusFlowHomeomorph_zero (projectedField s)

theorem family_add {ω : Set Torus} (i : LocalizedProjectedSpanning.Source ω)
    (s t : ℝ) (q : Torus) : family i (s + t) q = family i s (family i t q) :=
  torusFlowHomeomorph_add (projectedField i) s t q

theorem family_continuous {ω : Set Torus} (s : LocalizedProjectedSpanning.Source ω) :
    Continuous (fun p : ℝ × Torus => family s p.1 p.2) :=
  torusFlow_continuous (projectedField s)

theorem family_coordinate_contDiffAt {ω : Set Torus}
    (s : LocalizedProjectedSpanning.Source ω) (q : Torus) :
    ContDiffAt ℝ 1 (FlowAccessibility.coordinateFlow (chart q) family s) (0, chart q q) :=
  (coordinateFlow_contDiffAt projectedField q s).of_le (by simp)

theorem family_chart_hasDerivAt {ω : Set Torus}
    (s : LocalizedProjectedSpanning.Source ω) (q : Torus) :
    HasDerivAt (fun t => chart q (family s t q)) (LocalizedProjectedSpanning.value s q) 0 := by
  have h := chart_timeFlow_hasDerivAt (projectedField s) q
  rw [projected_chart_value] at h
  exact h

theorem orbit_mem_nhds {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) (q : Torus) :
    VisitingLoops.orbit (FlowAccessibility.flowGenerators (family (ω := ω))) q ∈ 𝓝 q :=
  FlowAccessibility.orbit_mem_nhds_of_spanning_flows (chart q) family family_zero
    family_continuous q (chart_mem_source q) (fun s => LocalizedProjectedSpanning.value s q)
    (fun s => family_coordinate_contDiffAt s q) (fun s => family_chart_hasDerivAt s q)
    (LocalizedProjectedSpanning.span_values_eq_top hω hne q)

/-- Finitely many words in genuine localized projected fields visit any
prescribed nonempty open set from every initial torus point. The words
themselves contain only finitely many physical source profiles. -/
theorem exists_finite_visiting_words {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (O : Set Torus) (hO : IsOpen O) (hOn : O.Nonempty) :
    ∃ words : Finset (List (VisitingLoops.Letter (LocalizedProjectedSpanning.Source ω × ℝ))),
      ∀ q : Torus, ∃ w ∈ words,
        VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators family) w q ∈ O :=
  VisitingLoops.exists_finite_visiting_words (FlowAccessibility.flowGenerators family)
    (orbit_mem_nhds hω hne) O hO hOn

/-- The smooth-clock construction is instantiated with actual flows.
For a supplied continuous nonnegative spatial cutoff equal to one on the
visited open set, every characteristic has a uniform positive visiting weight.
Only the cutoff data remain inputs, not the trajectory or its accessibility. -/
theorem exists_return_schedule {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (O : Set Torus) (hO : IsOpen O) (hOn : O.Nonempty)
    (χ : Torus → ℝ) (hχ : Continuous χ) (hχn : ∀ q, 0 ≤ χ q)
    (hχone : ∀ q ∈ O, χ q = 1) :
    ∃ words : List (List (SmoothFlowWords.Letter (LocalizedProjectedSpanning.Source ω))),
      ∃ δ : ℝ, 0 < δ ∧
      (∀ q, SmoothFlowWords.unitTrajectory family (VisitingLoops.concatenateLoops words) 0 q = q) ∧
      (∀ q, SmoothFlowWords.unitTrajectory family (VisitingLoops.concatenateLoops words) 1 q = q) ∧
      ∀ q, δ ≤ VisitingWeight.weight
        (SmoothFlowWords.unitTrajectory family (VisitingLoops.concatenateLoops words))
        (SmoothFlowWords.visitingWindow (VisitingLoops.concatenateLoops words)) χ q :=
  SmoothFlowWords.exists_return_schedule_of_spanning_flows chart family family_zero
    family_add family_continuous chart_mem_source
    (fun q s => LocalizedProjectedSpanning.value s q)
    (fun q s => family_coordinate_contDiffAt s q)
    (fun q s => family_chart_hasDerivAt s q)
    (LocalizedProjectedSpanning.span_values_eq_top hω hne) O hO hOn χ hχ hχn hχone

end FlowAnalysis.ProjectedFlowAccessibility

end
