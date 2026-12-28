module
public import SingleControl.GuardExists
public import SingleControl.CycleMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Material coordinates at the beginning, midpoint and end of a comparison cycle -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}


def label (t b : ℝ) (x : Plane) := Z.Φ (-t) (Y.Φ (-b) x)

theorem reconstruct (t b : ℝ) (x : Plane) :
    Y.Φ b (Z.Φ t (label Y Z t b x)) = x := by
  simp [label,← Z.group,← Y.group,Y.identity,Z.identity]

theorem label_zero (t : ℝ) (x : Plane) : label Y Z t 0 x = Z.Φ (-t) x := by
  simp [label,Y.identity]

theorem label_lipschitz (T R : ℝ) :
    ∃ L ≥ 0, ∀ t ∈ Icc (0:ℝ) T, ∀ a ∈ Icc (0:ℝ) 1,
      ∀ x ∈ closedBall (0:Plane) R, ∀ y ∈ closedBall (0:Plane) R,
        dist (label Y Z t a x) (label Y Z t a y) ≤ L * dist x y := by
  have h : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => label Y Z p.1.1 p.1.2 p.2) :=
    Z.joint.comp (contDiff_fst.fst.neg.prodMk (Y.joint.comp
      (contDiff_fst.snd.neg.prodMk contDiff_snd)))
  obtain ⟨L,hL⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (((convex_Icc 0 T).prod (convex_Icc 0 1)).prod (convex_closedBall (0:Plane) R))
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  refine ⟨L,L.coe_nonneg,?_⟩
  intro t ht a ha x hx y hy
  have hh := hL.dist_le_mul ((t,a),x) ⟨⟨ht,ha⟩,hx⟩ ((t,a),y) ⟨⟨ht,ha⟩,hy⟩
  have he : dist ((t,a),x) ((t,a),y) = dist x y := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  rw [he] at hh
  exact hh

def Leg (T r t b t' b' : ℝ) (a : Plane → ℝ → Plane) : Prop :=
  t ∈ Icc (0:ℝ) T ∧ b ∈ Icc (0:ℝ) 1 ∧
  ∀ y : Plane, a y 1 = y ∧ label Y Z t b (a y 0) = label Y Z t' b' y ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) T, ∃ v ∈ Icc (0:ℝ) r,
      a y s = Y.Φ v (Z.Φ u (label Y Z t' b' y))

theorem pos_leg (ht : 0 ≤ t) (hs : σ ∈ Icc (0:ℝ) r) (he : t + σ^3 * gain ≤ T) :
    Leg Y Z T r t 0 (t + σ^3 * gain) σ (posPath Y Z σ) := by
  have hσ := hs.1
  have hg := gain_pos
  refine ⟨⟨ht,by linarith only [he,show 0 ≤ σ^3*gain by positivity]⟩,
    left_mem_Icc.mpr zero_le_one,?_⟩
  intro y
  refine ⟨posPath_end Y Z σ y,?_,?_⟩
  · rw [posPath_source,label_zero,label,← Z.group,neg_add]
  intro s hs'
  have hc := accrued_range hs'
  have hp : P s ∈ Icc (0:ℝ) 1 := (forward ⟨s,hs'⟩).property
  refine ⟨t + σ^3 * accrued s,
    ⟨add_nonneg ht (mul_nonneg (by positivity) hc.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc.2 (by positivity))).trans he⟩,
    σ * P s,⟨mul_nonneg hσ hp.1,(mul_le_of_le_one_right hσ hp.2).trans hs.2⟩,?_⟩
  rw [posPath,plus,label,← Z.group,← Z.group]
  congr 2
  ring

theorem neg_leg (ht : t ∈ Icc (0:ℝ) T) (hs : σ ∈ Icc (0:ℝ) r) (hσ : σ ≤ 1) :
    Leg Y Z T r t σ t 0 (negPath Y σ) := by
  refine ⟨ht,⟨hs.1,hσ⟩,?_⟩
  intro y
  refine ⟨negPath_end Y σ y,?_,?_⟩
  · rw [negPath_source,label_zero,label,← Y.group,neg_add_cancel,Y.identity]
  intro s hs'
  have h := Cut.clock_mem hs.1 hs'
  refine ⟨t,ht,σ-Cut.clock σ s,⟨sub_nonneg.mpr h.2,(sub_le_self _ h.1).trans hs.2⟩,?_⟩
  rw [negPath,label_zero,← Z.group,add_neg_cancel,Z.identity]

end SingleControl.Reversal
