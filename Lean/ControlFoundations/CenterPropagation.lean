module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.Availability
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Separating the small vortices on a connected set of centers

If fields of the form C + H_z are available for every z in a neighborhood,
their differences H_z - H_w are available in that neighborhood. Thus the
class of H_z in the quotient by the available submodule is locally constant.
On a connected set of centers it is constant. One available sum H_a + H_b
then gives every H_z separately, since the scalar field is real.

This argument does not require a topology on the quotient or closedness of
the submodule. Connectedness is used only for a genuinely locally constant
map on the set of centers.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.CenterPropagation
open Set

variable {C V : Type*} [TopologicalSpace C] [PreconnectedSpace C]
  [AddCommGroup V] [Module ℝ V]

/-- Locally available differences propagate throughout a connected set. -/
theorem difference_mem_of_local (M : Submodule ℝ V) (H : C → V)
    (hloc : ∀ x : C, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, H y - H x ∈ M) (x y : C) : H x - H y ∈ M := by
  let q : C → V ⧸ M := fun z => Submodule.Quotient.mk (H z)
  have hq : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_exists_open q).mpr
    intro z
    obtain ⟨U, hU, hz, h⟩ := hloc z
    refine ⟨U, hU, hz, ?_⟩
    intro w hw
    exact (Submodule.Quotient.eq M).mpr (h w hw)
  exact (Submodule.Quotient.eq M).mp (hq.apply_eq_of_preconnectedSpace x y)

/-- A common additional field cancels on each neighborhood; it need not
itself belong to the submodule. -/
theorem difference_mem_of_common_part (M : Submodule ℝ V) (H : C → V)
    (hloc : ∀ x : C, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∃ c : V, ∀ y ∈ U, c + H y ∈ M) (x y : C) : H x - H y ∈ M := by
  apply difference_mem_of_local M H ?_ x y
  intro z
  obtain ⟨U, hU, hz, c, h⟩ := hloc z
  refine ⟨U, hU, hz, fun w hw => ?_⟩
  simpa only [add_sub_add_left_eq_sub] using M.sub_mem (h w hw) (h z hz)

/-- One available sum of two members, together with local common parts,
determines every individual member. No limiting argument is involved. -/
theorem mem_of_common_part_and_pair_sum (M : Submodule ℝ V) (H : C → V)
    (hloc : ∀ x : C, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∃ c : V, ∀ y ∈ U, c + H y ∈ M)
    (a b : C) (hsum : H a + H b ∈ M) (x : C) : H x ∈ M := by
  have hd := difference_mem_of_common_part M H hloc a b
  have htwice : (2 : ℝ) • H a ∈ M := by
    have h := M.add_mem hsum hd
    convert h using 1
    module
  have ha : H a ∈ M := by
    have h := M.smul_mem (1 / 2 : ℝ) htwice
    simpa only [smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h
  have h := M.add_mem (difference_mem_of_common_part M H hloc x a) ha
  simpa only [sub_add_cancel] using h

/-- Formulation in terms of actual availability, with arbitrary smooth
endpoint concatenation data. The spatial construction supplies the local
common parts and the one sum; this lemma supplies the individual seeds. -/
theorem available_of_common_part_and_pair_sum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : FlowAnalysis.Reachability X) (H : C → X)
    (hloc : ∀ x : C, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∃ c : X, ∀ y ∈ U, S.Available (c + H y))
    (a b : C) (hsum : S.Available (H a + H b)) (x : C) : S.Available (H x) :=
  mem_of_common_part_and_pair_sum S.availableSubmodule H hloc a b hsum x

/-- A connected continuous family of centers and uniformly sized
neighborhoods suffice. The common additional field can depend on the
parameter indexing the center, but is fixed within each neighborhood. -/
theorem mem_near_connected_family {B : Type*} [MetricSpace B]
    (M : Submodule ℝ V) (H : B → V) (center : C → B)
    (hc : Continuous center) (r : ℝ) (hr : 0 < r)
    (hloc : ∀ x : C, ∃ c : V, ∀ z ∈ Metric.ball (center x) r, c + H z ∈ M)
    (a b : C) (hsum : H (center a) + H (center b) ∈ M)
    (x : C) (z : B) (hz : z ∈ Metric.ball (center x) r) : H z ∈ M := by
  have hcenters (y : C) : H (center y) ∈ M := by
    apply mem_of_common_part_and_pair_sum M (H ∘ center) ?_ a b hsum y
    intro w
    obtain ⟨c, hparts⟩ := hloc w
    refine ⟨center ⁻¹' Metric.ball (center w) r, Metric.isOpen_ball.preimage hc, ?_, c, ?_⟩
    · exact Metric.mem_ball_self hr
    · intro v hv
      exact hparts (center v) hv
  obtain ⟨c, h⟩ := hloc x
  have hd := M.sub_mem (h z hz) (h (center x) (Metric.mem_ball_self hr))
  have hmem := M.add_mem hd (hcenters x)
  convert hmem using 1
  abel

end ControlFoundations.CenterPropagation
