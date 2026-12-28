module
public import Boundary.TimedFlow
public import Boundary.VectorEquiv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform bounds for reference trajectories

All images of the closed domain between two times lie in one compact
ball. This ball contains the closed domain itself by the identity law.
Lipschitz estimates for the velocity and the flow on this same ball
give the reference arcs and stability under a change of starting point.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Spatial Set MeasureTheory Metric Filter
open scoped ContDiff

variable {Ω Γ : Set Plane} {V : ℝ → Plane → Vec} {S : ℝ}

theorem spatial_distance (y z : Plane) : dist y z ≤ ‖vector y - vector z‖ := by
  rw [dist_eq_norm, Prod.norm_def]
  apply max_le
  · simpa [vector] using PiLp.norm_apply_le (vector y - vector z) 0
  · simpa [vector] using PiLp.norm_apply_le (vector y - vector z) 1

private theorem flow_ball (dom : Domain Ω Γ) (g : TimedFlow V) (hS : 0 < S) :
    ∃ R : ℝ, closure Ω ⊆ closedBall (0 : Plane) R ∧
      ∀ T ∈ Icc 0 S, ∀ t ∈ Icc 0 S, ∀ x ∈ Ω, g.move T t x ∈ closedBall (0 : Plane) R := by
  have hc : IsCompact (Icc (0 : ℝ) S) := isCompact_Icc
  obtain ⟨R, hR⟩ :=
    (((hc.prod hc).prod dom.bounded.isCompact_closure).image g.smooth.continuous).isBounded.subset_closedBall
      (0 : Plane)
  have h₀ : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.mpr hS.le
  refine ⟨R, fun x hx => hR ⟨((0,0),x), ⟨⟨h₀,h₀⟩,hx⟩, g.identity 0 x⟩, ?_⟩
  exact fun T hT t ht x hx => hR ⟨((T,t),x), ⟨⟨hT,ht⟩,subset_closure hx⟩, rfl⟩

theorem TimedFlow.arcs (dom : Domain Ω Γ) (g : TimedFlow V)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => V p.1 p.2)) (hS : 0 < S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T ∈ Icc 0 S, ∀ x ∈ Ω, ∀ a ∈ Icc 0 T,
      ReferenceArc Ω V T x a L (fun t => vector (g.move T (a+t) x)) := by
  obtain ⟨R, hR, hmove⟩ := flow_ball dom g hS
  obtain ⟨L, hL⟩ := hv.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc 0 S).prod (convex_closedBall (0 : Plane) R))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro T hT x hx a ha
  let Z := fun t : ℝ => g.move T (a+t) x
  have hZ : ContDiff ℝ ∞ Z :=
    g.smooth.comp ((contDiff_const.prodMk (contDiff_const.add contDiff_id)).prodMk contDiff_const)
  let v := fun t : ℝ => V (a+t) (Z t)
  have hc : Continuous v := hv.continuous.comp
    ((continuous_const.add continuous_id).prodMk hZ.continuous)
  have hm : MemLp v 2 (volume.restrict (Icc 0 (T-a))) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr (hc.norm.pow 2).integrableOn_Icc
  refine ⟨ha.1, ha.2, L.coe_nonneg, ?_, ⟨v, hm, ?_⟩, ?_⟩
  · exact ((vectorEquiv.contDiff.comp hZ).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    constructor
    · simpa only [Function.comp_def, one_smul] using
        (g.curve T x (a+t)).scomp t ((hasDerivAt_id' t).const_add a)
    intro y hy
    have htime : a+t ∈ Icc 0 S := ⟨add_nonneg ha.1 ht.1, by linarith only [ht.2,hT.2]⟩
    have h := hL.dist_le_mul (x := (a+t,y)) ⟨htime,hR (subset_closure hy)⟩
      (y := (a+t,Z t)) ⟨htime,hmove T hT (a+t) htime x hx⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
    rw [← dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_left (spatial_distance y (Z t)) L.coe_nonneg)
  · simp only [add_sub_cancel, g.identity]

theorem TimedFlow.stability_closure (dom : Domain Ω Γ) (g : TimedFlow V) (hS : 0 < S) :
    ∃ H : ℝ, 0 < H ∧ ∀ T ∈ Icc 0 S, ∀ x ∈ Ω, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ∀ y ∈ closure Ω, dist (g.move T t x) (g.move s t y) ≤
        H * ‖vector y - vector (g.move T s x)‖ := by
  obtain ⟨R, hR, hmove⟩ := flow_ball dom g hS
  have hc : Convex ℝ (Icc 0 S) := convex_Icc _ _
  obtain ⟨H, hH⟩ := g.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    ((hc.prod hc).prod (convex_closedBall (0 : Plane) R))
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  refine ⟨(H : ℝ) + 1, by positivity, ?_⟩
  intro T hT x hx s hs t ht y hy
  have h := hH.dist_le_mul (x := ((s,t),y)) ⟨⟨hs,ht⟩,hR hy⟩
    (y := ((s,t),g.move T s x)) ⟨⟨hs,ht⟩,hmove T hT s hs x hx⟩
  dsimp only at h
  rw [g.group] at h
  conv_rhs at h => rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [dist_comm]
  exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (spatial_distance y (g.move T s x)) dist_nonneg (by positivity))

theorem TimedFlow.stability (dom : Domain Ω Γ) (g : TimedFlow V) (hS : 0 < S) :
    ∃ H : ℝ, 0 < H ∧ ∀ T ∈ Icc 0 S, ∀ x ∈ Ω, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ∀ y ∈ frontier Ω, dist (g.move T t x) (g.move s t y) ≤
        H * ‖vector y - vector (g.move T s x)‖ := by
  obtain ⟨H,hH,h⟩ := g.stability_closure dom hS
  exact ⟨H,hH,fun T hT x hx s hs t ht y hy =>
    h T hT x hx s hs t ht y (frontier_subset_closure hy)⟩

end LocalizedBoundary
