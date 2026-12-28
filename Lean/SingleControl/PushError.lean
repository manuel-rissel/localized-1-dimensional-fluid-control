module
public import SingleControl.ComparisonCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Velocity error caused by composition of the two clocks -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff

variable {K D C : Set Plane} {u v : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow D v)

theorem push_zero (x : Plane) : push Y Z 0 x = Z.Z x := by
  have he : Y.Φ 0 = id := funext Y.identity
  simp [push,he]

theorem push_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => push Y Z p.1 p.2) := by
  let G := fun p : ℝ × Plane => Y.Φ (-p.1) p.2
  have hg : ContDiff ℝ ∞ G := Y.joint.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have h := (((Y.joint.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk hg)).clm_apply ((contDiff_const (c := (0:ℝ))).prodMk (Z.smooth.comp hg)))
  have he (p : ℝ × Plane) : push Y Z p.1 p.2 =
      fderiv ℝ (joint Y) (p.1,G p) ((0:ℝ),Z.Z (G p)) := (spatial Y _ _ _).symm
  simp_rw [he]
  exact h

theorem push_bound (hc : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ t ∈ Icc (0:ℝ) 1,
      dist (push Y Z t x) (Z.Z x) ≤ M*t := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨M,hM⟩ := (push_smooth Y Z).contDiffOn.exists_lipschitzOnWith
    (by simp) ((convex_Icc (0:ℝ) 1).prod (convex_closedBall (0:Plane) R))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨M,M.coe_nonneg,fun x hx t ht => ?_⟩
  have hb : x ∈ closedBall (0:Plane) R := by
    simpa [mem_closedBall] using hR x hx
  have h := hM.dist_le_mul (t,x) ⟨ht,hb⟩ ((0:ℝ),x) ⟨left_mem_Icc.mpr zero_le_one,hb⟩
  simpa [Prod.dist_eq,Real.norm_eq_abs,abs_of_nonneg ht.1,ht.1,push_zero] using h

theorem fourth (hc : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C, ∀ s ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (0:ℝ) 1,
      dist ((σ^3*moment s) • push Y Z (σ*P s) x)
        ((σ^3*moment s) • Z.Z x) ≤ B*σ^4 := by
  obtain ⟨M,hM,hb⟩ := push_bound Y Z hc
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    moment_continuous.continuousOn
  refine ⟨|N| *M,by positivity,fun x hx s hs σ hσ => ?_⟩
  have hp : P s ∈ Icc (0:ℝ) 1 := (forward ⟨s,hs⟩).property
  have ht : σ*P s ≤ σ := mul_le_of_le_one_right hσ.1 hp.2
  have h := (hb x hx _ ⟨mul_nonneg hσ.1 hp.1,ht.trans hσ.2⟩).trans
    (mul_le_mul_of_nonneg_left ht hM)
  rw [dist_eq_norm,← smul_sub,norm_smul,norm_mul,← dist_eq_norm,norm_pow,
    Real.norm_eq_abs,abs_of_nonneg hσ.1]
  have hs' := hσ.1
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ((hN s hs).trans (le_abs_self _))
    (pow_nonneg hs' 3)) h dist_nonneg (by positivity)).trans_eq (by ring)

end SingleControl.Reversal
