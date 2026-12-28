module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicForwardFlow
public import FlowAnalysis.PuncturedTorus

@[expose] public section

/-!
# Descent of the constructed complete flows to the actual quotient torus

Lattice equivariance supplies the quotient map, and the open quotient property
proves joint continuity. The descended maps satisfy the exact group and inverse
identities and are genuine homeomorphisms of the torus.
-/

noncomputable section

namespace FlowAnalysis.PeriodicFlowTorus

open Set Periodization LocalTorusForcing TorusFourier PeriodicForwardFlow

abbrev Plane := ℝ × ℝ

theorem toTorus_isOpenQuotientMap : IsOpenQuotientMap toTorus := by
  have hq : IsOpenQuotientMap
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))
  exact (Homeomorph.finTwoArrow.symm.isOpenQuotientMap).comp hq

def representative (q : Torus) : Plane := Classical.choose (toTorus_surjective q)

theorem representative_spec (q : Torus) : toTorus (representative q) = q :=
  Classical.choose_spec (toTorus_surjective q)

theorem toTorus_flow_eq_of_toTorus_eq (Z : Field) (t : ℝ) {p q : Plane}
    (hpq : toTorus p = toTorus q) : toTorus (flow Z t p) = toTorus (flow Z t q) := by
  obtain ⟨n, rfl⟩ := (PuncturedTorus.toTorus_eq_iff_mem_poles p q).mp hpq
  rw [flow_shift, toTorus_shift]

def torusFlow (Z : Field) (t : ℝ) (q : Torus) : Torus :=
  toTorus (flow Z t (representative q))

theorem torusFlow_toTorus (Z : Field) (t : ℝ) (p : Plane) :
    torusFlow Z t (toTorus p) = toTorus (flow Z t p) :=
  toTorus_flow_eq_of_toTorus_eq Z t (representative_spec (toTorus p))

theorem torusFlow_zero (Z : Field) (q : Torus) : torusFlow Z 0 q = q := by
  rw [torusFlow, flow_zero, representative_spec]

theorem torusFlow_add (Z : Field) (s t : ℝ) (q : Torus) :
    torusFlow Z (s + t) q = torusFlow Z s (torusFlow Z t q) := by
  change toTorus (flow Z (s + t) (representative q)) =
    torusFlow Z s (toTorus (flow Z t (representative q)))
  rw [torusFlow_toTorus, flow_add]

theorem torusFlow_neg_left (Z : Field) (t : ℝ) (q : Torus) :
    torusFlow Z (-t) (torusFlow Z t q) = q := by
  rw [← torusFlow_add, neg_add_cancel, torusFlow_zero]

theorem torusFlow_neg_right (Z : Field) (t : ℝ) (q : Torus) :
    torusFlow Z t (torusFlow Z (-t) q) = q := by
  rw [← torusFlow_add, add_neg_cancel, torusFlow_zero]

theorem torusFlow_continuous (Z : Field) :
    Continuous (fun p : ℝ × Torus => torusFlow Z p.1 p.2) := by
  have hq : IsOpenQuotientMap
      (Prod.map (id : ℝ → ℝ) toTorus) :=
    (Homeomorph.refl ℝ).isOpenQuotientMap.prodMap toTorus_isOpenQuotientMap
  apply hq.continuous_comp_iff.mp
  change Continuous (fun p : ℝ × Plane => torusFlow Z p.1 (toTorus p.2))
  simpa only [torusFlow_toTorus, Function.comp_def] using
    toTorus_continuous.comp (flow_continuous Z)

def torusFlowHomeomorph (Z : Field) (t : ℝ) : Torus ≃ₜ Torus where
  toFun := torusFlow Z t
  invFun := torusFlow Z (-t)
  left_inv := torusFlow_neg_left Z t
  right_inv := torusFlow_neg_right Z t
  continuous_toFun := (torusFlow_continuous Z).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (torusFlow_continuous Z).comp (continuous_const.prodMk continuous_id)

theorem torusFlowHomeomorph_zero (Z : Field) :
    torusFlowHomeomorph Z 0 = Homeomorph.refl Torus := by
  apply Homeomorph.ext
  intro q
  exact torusFlow_zero Z q

theorem torusFlowHomeomorph_add (Z : Field) (s t : ℝ) (q : Torus) :
    torusFlowHomeomorph Z (s + t) q =
      torusFlowHomeomorph Z s (torusFlowHomeomorph Z t q) :=
  torusFlow_add Z s t q

theorem projected_torusFlow_toTorus {ω : Set Torus}
    (s : LocalizedProjectedSpanning.Source ω) (t : ℝ) (p : Plane) :
    torusFlow (projectedField s) t (toTorus p) = toTorus (flow (projectedField s) t p) :=
  torusFlow_toTorus (projectedField s) t p

end FlowAnalysis.PeriodicFlowTorus

end
