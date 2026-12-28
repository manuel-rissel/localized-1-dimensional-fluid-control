module
public import SingleControl.ChartPull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform velocity approximation on the physical compact set -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket Set
open scoped ContDiff

variable {w f : Plane → ℝ} {z : Plane → Plane} {D : Set Plane} {x : Plane} {ε : ℝ}

theorem size_cont (hw : ContDiffAt ℝ 1 w x) (hz : ContDiffAt ℝ 1 z x) (e : Plane) :
    ContinuousAt (size w z e) x := by
  have h₁ := (hw.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := e))
  have h₂ := (hz.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := e))
  exact (h₁.abs.add (hw.continuousAt.mul h₂.fst).abs).add (hw.continuousAt.mul h₂.snd).abs

theorem velocity (hc : IsCompact D)
    (hw : ∀ x ∈ D, ContDiffAt ℝ 1 w x) (hz : ∀ x ∈ D, ContDiffAt ℝ 1 z x)
    (hu : ∀ x ∈ D, 0 ≤ (z x).2) (hf : ContDiff ℝ 2 f) (h0 : ∀ t, f (t,0) = 0)
    (he : 0 < ε) :
    ∃ p, OddPoly p ∧ ∀ x ∈ D,
      dist (Extension.field (pull w z f) x) (Extension.field (pull w z p) x) ≤ ε := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn
    (f := z) (fun x hx => (hz x hx).continuousAt.continuousWithinAt)
  have hb (x) (hx : x ∈ D) : z x ∈ box |R| := by
    have h := (hR x hx).trans (le_abs_self R)
    exact ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using (norm_fst_le (z x)).trans h),
      hu x hx, (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (norm_snd_le (z x)).trans h)⟩
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := fun x => max (size w z one x)
    (size w z two x)) (fun x hx => ContinuousAt.continuousWithinAt ((size_cont (hw x hx) (hz x hx) one).max
      (size_cont (hw x hx) (hz x hx) two)))
  have hd : 0 < ε / (|M|+1) := by positivity
  obtain ⟨p,hp,h⟩ := first_order hf h0 (abs_nonneg R) hd
  refine ⟨p,hp,fun x hx => ?_⟩
  have hk := error ((hw x hx).differentiableAt (by simp)) ((hz x hx).differentiableAt
    (by simp)) (hf.differentiable (by norm_num) (z x))
    (hp.smooth.differentiable (by norm_num) (z x)) (h (z x) (hb x hx))
  have hs : max (size w z one x) (size w z two x) ≤ |M| + 1 :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hM x hx).trans ((le_abs_self M).trans (by linarith)))
  have ha := max_le_iff.mp hs
  have hj {b : ℝ} (hh : b ≤ |M| + 1) : b * (ε / (|M| + 1)) ≤ ε :=
    (mul_le_mul_of_nonneg_right hh hd.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  rw [Extension.field,Extension.field,Prod.dist_eq,max_le_iff]
  simp only [dist_neg_neg,Real.dist_eq]
  exact ⟨(hk two).trans (hj ha.2),(hk one).trans (hj ha.1)⟩

end SingleControl.Chart
