module
public import SingleControl.FrontInitialTest
public import Boundary.TimedArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One family of reference arcs for every compression scale -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m : Plane → ℝ} (Y : Extension.Flow K m)

def base (σ t : ℝ) (y : Plane) := σ • (ψ t • vector (Y.Z y))

theorem arc_deriv (x : Plane) (s σ t : ℝ) :
    HasDerivAt (fun r => vector (arc Y x s r σ)) (base Y σ t (arc Y x s t σ)) t := by
  have h := (Y.curve x _).scomp t (((P_deriv t).sub_const (P s)).const_mul σ)
  have he := vectorEquiv.hasFDerivAt.comp_hasDerivAt t h
  rw [map_smul,mul_smul] at he
  exact he

theorem arc_smooth (x : Plane) (s σ : ℝ) : ContDiff ℝ ∞ (fun r => arc Y x s r σ) := by
  have hp : ContDiff ℝ ∞ P := primitive_smooth smooth
  exact Y.joint.comp ((contDiff_const.mul (hp.sub contDiff_const)).prodMk contDiff_const)

theorem arc_uniform (dom : Domain Ω Γ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ σ ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Ω,
      ReferenceArc Ω (base Y σ) s x 0 L (fun t => vector (arc Y x s t σ)) := by
  have hc := dom.bounded.isCompact_closure
  obtain ⟨R,hr⟩ := (((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod hc).image
    Y.joint.continuous).isBounded.subset_closedBall (0 : Plane)
  have hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => ψ p.1 • vector (Y.Z p.2)) :=
    (smooth.comp contDiff_fst).smul (vectorEquiv.contDiff.comp (Y.smooth.comp contDiff_snd))
  obtain ⟨L,hL⟩ := hv.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc 0 1).prod (convex_closedBall (0 : Plane) R))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨L,L.coe_nonneg,?_⟩
  intro σ hσ s hs x hx
  let z := fun t => arc Y x s t σ
  let v := fun t => base Y σ t (z t)
  have hZ : ContDiff ℝ ∞ z := arc_smooth Y x s σ
  have hv' : Continuous v :=
    (continuous_const (y := σ)).smul (hv.continuous.comp (continuous_id.prodMk hZ.continuous))
  have hm : MemLp v 2 (volume.restrict (Icc 0 (s-0))) :=
    (memLp_two_iff_integrable_sq_norm hv'.aestronglyMeasurable).mpr
      (hv'.norm.pow 2).integrableOn_Icc
  refine ⟨le_rfl,hs.1,L.coe_nonneg,?_,⟨v,hm,?_⟩,?_⟩
  · exact ((vectorEquiv.contDiff.comp hZ).of_le (by simp :
      (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine ⟨arc_deriv Y x s σ t,?_⟩
    intro y hy
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2,hs.2]⟩
    have hB : σ * (P t - P s) ∈ Icc (-1:ℝ) 1 := by
      have ha : P t ∈ Icc (0:ℝ) 1 := (forward ⟨t,ht'⟩).property
      have hb : P s ∈ Icc (0:ℝ) 1 := (forward ⟨s,hs⟩).property
      have h := mul_le_mul_of_nonneg_left ha.2 hσ.1
      have h' := mul_le_mul_of_nonneg_left hb.2 hσ.1
      constructor <;> linarith [hσ.2,mul_nonneg hσ.1 ha.1,mul_nonneg hσ.1 hb.1]
    have hx' : z t ∈ closedBall (0:Plane) R :=
      hr ⟨(_,x),⟨hB,subset_closure hx⟩,rfl⟩
    have hy' : y ∈ closedBall (0:Plane) R :=
      hr ⟨((0:ℝ),y),⟨by norm_num,subset_closure hy⟩,Y.identity y⟩
    have h := hL.dist_le_mul (x := (t,y)) ⟨ht',hy'⟩ (y := (t,z t)) ⟨ht',hx'⟩
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at h
    rw [zero_add]
    unfold v base
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hσ.1,← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hσ.2).trans
      (h.trans (mul_le_mul_of_nonneg_left (spatial_distance y (z t)) L.coe_nonneg))
  · simp [arc,Y.identity]

end SingleControl.Reversal
