module

public import Planar.ArcProof.WallOrbit
public import Planar.Arcs
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Placing two prescribed arclength intervals on one wall orbit

The second interval starts at its first forward occurrence. Disjointness
ensures there is no return to the initial point until after the outlet.
Continuity then leaves room to extend the chart at both ends.
-/

@[expose] public noncomputable section
namespace Planar.ArcControl
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}

theorem Arcs.frontier_mem (c : Arcs Ω Γ) (h : Domain Ω Γ) {y : ℝ}
    (hy : y ∈ Icc 0 c.L ∪ Icc c.d c.e) : c.ξ y ∈ frontier Ω := by
  obtain ⟨U,_,hΓ⟩ := h.arc
  have hsub : Γ ⊆ frontier Ω := by rw [hΓ]; exact inter_subset_right
  exact hsub (c.wall hy)

namespace WallMotion
variable (w : WallMotion dom) (c : Arcs Ω Γ)

theorem prescribed_normal {y : ℝ} (hy : y ∈ Icc 0 c.L ∪ Icc c.d c.e) :
    gradient w.ψ (c.ξ y) = c.n y := by
  obtain ⟨ρ,hs,h₀,hn,hw,he⟩ := c.normal y hy
  have hz := c.frontier_mem dom hy
  rw [(w.wall _ hz).2,WallDepth.wallNormal_eq dom hz hs h₀ hn hw,he]

theorem prescribed_curve {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc 0 c.L ∪ Icc c.d c.e) {y : ℝ} (hy : y ∈ Icc a b) :
    w.path (c.ξ a) (y-a) = c.ξ y := by
  obtain ⟨R,hR⟩ := dom.bounded.closure.subset_closedBall (0 : Plane)
  obtain ⟨K,hK⟩ := w.flow.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
  let γ : ℝ → Plane := fun t => w.path (c.ξ a) (t-a)
  have hg : Continuous γ := (w.path_smooth _).continuous.comp (continuous_id.sub continuous_const)
  have he : EqOn γ c.ξ (Icc a b) := by
    refine ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => w.flow.Z) (s := fun _ => Metric.closedBall 0 R)
      (fun _ _ => hK) hg.continuousOn ?_ ?_ c.smooth.continuous.continuousOn ?_ ?_ ?_
    · intro t _
      have hu := (w.curve (c.ξ a) (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
      exact (show HasDerivAt γ (w.flow.Z (γ t)) t by simpa [γ,Function.comp_def] using hu).hasDerivWithinAt
    · intro t _
      exact hR (w.on_wall (c.frontier_mem dom (hsub (left_mem_Icc.mpr hab))) (t-a)).1
    · intro t ht
      have h := hsub (Ico_subset_Icc_self ht)
      refine ((c.smooth.differentiable (by simp) t).hasDerivAt.congr_deriv ?_).hasDerivWithinAt
      apply vectorEquiv.injective
      rw [vectorEquiv_apply,vectorEquiv_apply,c.oriented t h,
        w.vector_field (c.frontier_mem dom h),w.prescribed_normal c h]
    · exact fun t ht => hR (c.frontier_mem dom (hsub (Ico_subset_Icc_self ht))).1
    · simp [γ]
  exact he hy

theorem inlet_curve {y : ℝ} (hy : y ∈ Icc 0 c.L) :
    w.path (c.ξ 0) y = c.ξ y := by
  simpa using w.prescribed_curve c c.pos.le subset_union_left hy

theorem outlet_curve {s : ℝ} (hs : w.path (c.ξ 0) s = c.ξ c.d) {y : ℝ}
    (hy : y ∈ Icc c.d c.e) : w.path (c.ξ 0) (s+(y-c.d)) = c.ξ y := by
  rw [add_comm,w.path_add,hs]
  exact w.prescribed_curve c c.length_pos.le subset_union_right hy

theorem first_outlet (hc : IsPreconnected (frontier Ω)) :
    ∃ s : ℝ, c.L < s ∧ w.path (c.ξ 0) s = c.ξ c.d ∧
      ∀ t ∈ Ioc 0 (s+(c.e-c.d)), w.path (c.ξ 0) t ≠ c.ξ 0 := by
  have hx : 0 ∈ Icc 0 c.L ∪ Icc c.d c.e := Or.inl (left_mem_Icc.mpr c.pos.le)
  have hy : c.d ∈ Icc 0 c.L ∪ Icc c.d c.e := Or.inr (left_mem_Icc.mpr c.length_pos.le)
  obtain ⟨b,hb,he⟩ := w.reaches_after hc (c.frontier_mem dom hx) (c.frontier_mem dom hy) 0
  let A := Icc 0 b ∩ {t | w.path (c.ξ 0) t = c.ξ c.d}
  have ha : IsCompact A := isCompact_Icc.inter_right
    (isClosed_eq (w.path_smooth _).continuous continuous_const)
  obtain ⟨s,hs,hm⟩ := ha.exists_isMinOn ⟨b,⟨hb.le,le_rfl⟩,he⟩ continuousOn_id
  have hs' : w.path (c.ξ 0) s = c.ξ c.d := hs.2
  have hL : c.L < s := by
    by_contra! h
    have hi : s ∈ Icc 0 c.L := ⟨hs.1.1,h⟩
    exact c.gap.not_ge ((c.inj (Or.inl hi) hy ((w.inlet_curve c hi).symm.trans hs')) ▸ h)
  refine ⟨s,hL,hs',?_⟩
  intro t ht h
  by_cases hts : t ≤ s
  · have hh : w.path (c.ξ 0) (s-t) = c.ξ c.d := by
      calc
        _ = w.path (w.path (c.ξ 0) t) (s-t) := congrArg (fun z => w.path z (s-t)) h.symm
        _ = _ := by rw [← w.path_add,sub_add_cancel,hs']
    have hin : s-t ∈ A := ⟨⟨sub_nonneg.mpr hts,(sub_le_self _ ht.1.le).trans hs.1.2⟩,hh⟩
    exact (sub_lt_self s ht.1).not_ge (hm hin)
  have hi : c.d+(t-s) ∈ Icc c.d c.e := by constructor <;> linarith [ht.2]
  have ho := w.outlet_curve c hs' hi
  rw [show s + (c.d+(t-s)-c.d) = t by ring,h] at ho
  have := c.inj hx (Or.inr hi) ho
  linarith [hi.1,c.pos,c.gap]

/-- The room on either side also supplies a point outside the closed chart. -/
theorem room {x : Plane} {u : ℝ} (hu : 0 < u)
    (hn : ∀ t ∈ Ioc 0 u, w.path x t ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn (w.path x) (Icc (-δ) (u+δ)) := by
  have hne := hn u ⟨hu,le_rfl⟩
  obtain ⟨a,b,hab,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((w.path_smooth x).continuous.continuousAt.eventually_ne hne)
  let δ := (b-u)/3
  have hδ : 0 < δ := by unfold δ; linarith [hab.2]
  have hneq (t : ℝ) (ht : t ∈ Ioc 0 (u+2*δ)) : w.path x t ≠ x := by
    rcases le_or_gt t u with h|h
    · exact hn t ⟨ht.1,h⟩
    exact hh ⟨hab.1.trans h, by unfold δ at *; linarith [ht.2,hab.2]⟩
  have lt_ne {s t : ℝ} (hs : s ∈ Icc (-δ) (u+δ)) (ht : t ∈ Icc (-δ) (u+δ))
      (hlt : s < t) (he : w.path x s = w.path x t) : False := by
    apply hneq (t-s) ⟨sub_pos.mpr hlt,by linarith [ht.2,hs.1]⟩
    rw [sub_eq_neg_add,w.path_add,← he,← w.path_add,neg_add_cancel,w.path_zero]
  refine ⟨δ,hδ,?_⟩
  intro s hs t ht he
  exact le_antisymm (le_of_not_gt fun h => lt_ne ht hs h he.symm)
    (le_of_not_gt fun h => lt_ne hs ht h he)

end WallMotion
end Planar.ArcControl
