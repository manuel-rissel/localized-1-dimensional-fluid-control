module
public import SingleControl.FoldWall
import Planar.WallData.Normal
import Planar.Travel.Arclength
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A reversing rigid motion preserving a bounded domain is a mirror -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied SingleControl.Reflection
open Planar.InletProof (flux flux_in flux_out)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ D : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {x : Plane}

theorem Move.linear_involutive (M : Move) (hs : M.e = -1) : Function.Involutive M.L := by
  intro y
  apply Prod.ext
  · simp [Move.L,flip_apply,Separate.rotation,Rigidity.Rigid.linear,hs]
    linear_combination y.1 * M.R.unit
  · simp [Move.L,flip_apply,Separate.rotation,Rigidity.Rigid.linear,hs]
    linear_combination y.2 * M.R.unit

theorem push_vector (M : Move) (y : Plane) : push M (vectorEquiv y) = vectorEquiv (M.L y) := by
  change vectorEquiv (M.L (vectorEquiv.symm (vectorEquiv y))) = _
  rw [vectorEquiv.symm_apply_apply]

/-- To rule out a nontrivial translation, maximize its projection on the
compact closure. The argument only requires forward invariance. -/
theorem translation_zero (dom : Domain Ω Γ) (v : Plane)
    (hm : MapsTo (fun x => x + v) Ω Ω) : v = 0 := by
  let f (x : Plane) := ⟪vectorEquiv v,vectorEquiv x⟫_ℝ
  have hc : Continuous f := continuous_const.inner vectorEquiv.continuous
  obtain ⟨x,hx,hmax⟩ := dom.bounded.isCompact_closure.exists_isMaxOn
    dom.nonempty.closure hc.continuousOn
  have h : f (x+v) ≤ f x :=
    hmax (hm.closure (continuous_id.add continuous_const) hx)
  unfold f at h
  rw [map_add,inner_add_right,add_le_iff_nonpos_right] at h
  by_contra hn
  exact h.not_gt (real_inner_self_pos.mpr (by simpa only [map_zero] using vectorEquiv.injective.ne hn))

theorem Move.shift_neg (M : Move) (dom : Domain Ω Γ) (hs : M.e = -1)
    (hm : MapsTo M.act Ω Ω) : M.L M.shift = -M.shift := by
  apply eq_neg_of_add_eq_zero_left
  apply translation_zero dom
  intro y hy
  have h := hm (hm hy)
  rw [Move.act,Move.act,map_add,M.linear_involutive hs y,add_assoc] at h
  exact h

/-- A negative orientation gives an involution on the tangent plane.
Boundedness removes the possible translation in the square. -/
theorem as_mirror (M : Move) (dom : Domain Ω Γ) (hs : M.e = -1)
    (hm : MapsTo M.act Ω Ω) : ∃ S : Mirror, S.act = M.act := by
  have hi : Function.Involutive (push M) := by
    intro v
    obtain ⟨x,rfl⟩ := vectorEquiv.surjective v
    rw [push_vector,push_vector,M.linear_involutive hs x]
  have ht (v : Vec) : push M (turn v) = -turn (push M v) := by
    rw [turn_push,hs,neg_one_smul]
  let o : Vec := (2:ℝ)⁻¹ • vectorEquiv M.shift
  have ho : push M o = -o := by
    unfold o
    rw [map_smul,push_vector,M.shift_neg dom hs hm,map_neg,smul_neg]
  have hh : o + o = vectorEquiv M.shift := by
    unfold o
    rw [← two_smul ℝ,smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
  refine ⟨⟨o,push M,hi,ht⟩,?_⟩
  funext x
  apply vectorEquiv.injective
  change vectorEquiv (vectorEquiv.symm (push M (vectorEquiv x - o) + o)) =
    vectorEquiv (M.L x + M.shift)
  rw [vectorEquiv.apply_symm_apply,map_sub,ho,sub_neg_eq_add,add_assoc,hh,
    map_add,push_vector]

end SingleControl.Fold
