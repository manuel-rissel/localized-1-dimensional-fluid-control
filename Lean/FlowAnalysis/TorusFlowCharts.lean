module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicFlowTorus
public import FlowAnalysis.FlowAccessibility

@[expose] public section

/-!
# Concrete quotient charts for the constructed periodic flows

The coordinate charts are actual local inverses of the standard quotient map.
Near time zero their coordinate flow expressions equal the constructed planar
flows on a whole spacetime neighborhood. This transfers regularity and the ODE
to the charted accessibility argument without assuming chart compatibility.
-/

noncomputable section

namespace FlowAnalysis.TorusFlowCharts

open Set Filter Periodization LocalTorusForcing TorusFourier PeriodicForwardFlow PeriodicFlowTorus
open scoped Topology

abbrev Plane := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def coveringChart (p : Plane) : OpenPartialHomeomorph Plane Torus :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) (p.1 - 1 / 2)).prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (p.2 - 1 / 2))).trans
      (Homeomorph.finTwoArrow.symm.toOpenPartialHomeomorph)

theorem coveringChart_apply (p x : Plane) : coveringChart p x = toTorus x := rfl

theorem coveringChart_mem_source (p : Plane) : p ∈ (coveringChart p).source := by
  change (p.1 ∈ Ioo (p.1 - 1 / 2) (p.1 - 1 / 2 + 1) ∧
    p.2 ∈ Ioo (p.2 - 1 / 2) (p.2 - 1 / 2 + 1)) ∧ True
  constructor
  · constructor <;> constructor <;> linarith
  · trivial

def chart (q : Torus) : OpenPartialHomeomorph Torus Plane :=
  (coveringChart (PeriodicFlowTorus.representative q)).symm

theorem chart_symm_apply (q : Torus) (x : Plane) : (chart q).symm x = toTorus x := rfl

theorem chart_mem_source (q : Torus) : q ∈ (chart q).source := by
  change q ∈ (coveringChart (PeriodicFlowTorus.representative q)).target
  have h := (coveringChart (PeriodicFlowTorus.representative q)).map_source
    (coveringChart_mem_source (PeriodicFlowTorus.representative q))
  simpa only [coveringChart_apply, representative_spec] using h

theorem chart_self (q : Torus) : chart q q = PeriodicFlowTorus.representative q := by
  change (coveringChart (PeriodicFlowTorus.representative q)).symm q =
    PeriodicFlowTorus.representative q
  have h := (coveringChart (PeriodicFlowTorus.representative q)).left_inv
    (coveringChart_mem_source (PeriodicFlowTorus.representative q))
  simpa only [coveringChart_apply, representative_spec] using h

theorem chart_toTorus (q : Torus) {x : Plane} (hx : x ∈ (chart q).target) :
    chart q (toTorus x) = x :=
  (chart q).right_inv hx

theorem coordinateFlow_eventually {I : Type*} (Z : I → Field) (q : Torus) (i : I) :
    FlowAccessibility.coordinateFlow (chart q) (fun j => torusFlowHomeomorph (Z j)) i
      =ᶠ[𝓝 (0, chart q q)] (fun p : ℝ × Plane => flow (Z i) p.1 p.2) := by
  have htarget : ∀ᶠ p : ℝ × Plane in 𝓝 (0, chart q q),
      flow (Z i) p.1 p.2 ∈ (chart q).target :=
    (flow_continuous (Z i)).continuousAt
      ((chart q).open_target.mem_nhds (by
        rw [flow_zero]
        exact (chart q).map_source (chart_mem_source q)))
  filter_upwards [htarget] with p hp
  change chart q (torusFlow (Z i) p.1 ((chart q).symm p.2)) = flow (Z i) p.1 p.2
  rw [chart_symm_apply, torusFlow_toTorus]
  exact chart_toTorus q hp

theorem chart_timeFlow_eventually (Z : Field) (q : Torus) :
    (fun t => chart q (torusFlow Z t q)) =ᶠ[𝓝 0]
      (fun t => flow Z t (chart q q)) := by
  have he := (coordinateFlow_eventually (fun _ : Unit => Z) q ()).comp_tendsto
    (continuous_id.prodMk continuous_const).continuousAt
  change (fun t => chart q (torusFlow Z t ((chart q).symm (chart q q)))) =ᶠ[𝓝 0]
    (fun t => flow Z t (chart q q)) at he
  simpa only [(chart q).left_inv (chart_mem_source q)] using he

theorem chart_timeFlow_hasDerivAt (Z : Field) (q : Torus) :
    HasDerivAt (fun t => chart q (torusFlow Z t q)) (Z.value (chart q q)) 0 := by
  have hd := flow_hasDerivAt Z 0 (chart q q)
  rw [flow_zero] at hd
  exact hd.congr_of_eventuallyEq (chart_timeFlow_eventually Z q)

theorem projected_chart_value {ω : Set Torus}
    (s : LocalizedProjectedSpanning.Source ω) (q : Torus) :
    (projectedField s).value (chart q q) = LocalizedProjectedSpanning.value s q := by
  rw [chart_self]
  have h := LocalizedProjectedSpanning.value_toTorus s (PeriodicFlowTorus.representative q)
  rw [representative_spec] at h
  exact h.symm

end FlowAnalysis.TorusFlowCharts

end
