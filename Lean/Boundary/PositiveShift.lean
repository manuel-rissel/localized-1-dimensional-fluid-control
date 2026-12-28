module

public import Boundary.SteadyExtension
public import Boundary.Spatial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strict increase along a short piece of reversed flow

The signed derivative is positive on a neighbourhood of the endpoint.
Joint continuity of the flow keeps the whole short orbit in this
neighbourhood for all sufficiently close starting points.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set Filter
open scoped Topology ContDiff

theorem positive_shift {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
    {A : Plane → ℝ} {x : Plane} {k : ℝ} (ha : ContDiffAt ℝ ∞ A x)
    (hs : 0 < k * fderiv ℝ A x (-g.Z x)) :
    ∀ᶠ p : ℝ × Plane in 𝓝 (0,x), 0 < p.1 → k * A p.2 < k * A (g.Φ (-p.1) p.2) := by
  let D (y : Plane) := k * fderiv ℝ A y (-g.Z y)
  have hc : ContinuousAt D x :=
    continuousAt_const.mul ((ha.continuousAt_fderiv (by simp)).clm_apply
      g.smooth.continuous.continuousAt.neg)
  have hA : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ A y ∧ 0 < D y := by
    have h₁ : ContDiffAt ℝ 1 A x := ha.of_le (by simp)
    filter_upwards [h₁.eventually (by simp), hc.tendsto.eventually (lt_mem_nhds hs)]
      with y hy hp using ⟨hy.differentiableAt one_ne_zero,hp⟩
  let Φ (p : ℝ × Plane) := g.Φ (-p.1) p.2
  have hΦ : Continuous Φ := g.joint.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have ht : Tendsto Φ (𝓝 (0,x)) (𝓝 x) := by
    simpa only [Φ,neg_zero,g.identity] using hΦ.tendsto (0,x)
  obtain ⟨ε,hε,hclose⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hA)
  refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,?_⟩
  rintro ⟨t,y⟩ hty (hp : 0 < t)
  let f (s : ℝ) := k * A (g.Φ (-s) y)
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      HasDerivAt f (D (g.Φ (-s) y)) s ∧ 0 < D (g.Φ (-s) y) := by
    have hsy : dist (s,y) ((0:ℝ),x) < ε := by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hp.le,
        abs_of_nonneg hs.1,max_lt_iff] at hty ⊢
      exact ⟨hs.2.trans_lt hty.1,hty.2⟩
    obtain ⟨ha',hpos⟩ := hclose hsy
    have hpath : HasDerivAt (fun r => g.Φ (-r) y) (-g.Z (g.Φ (-s) y)) s := by
      simpa [Function.comp_def] using
        (g.curve y (-s)).scomp (h := fun r => -r) s (hasDerivAt_id' s).neg
    exact ⟨(ha'.hasFDerivAt.comp_hasDerivAt s hpath).const_mul k,hpos⟩
  have hmono : StrictMonoOn f (Icc (0:ℝ) t) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).2.trans_eq
        (hd s (interior_subset hs)).1.deriv.symm)
  simpa only [f,neg_zero,g.identity] using
    hmono (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) hp

end LocalizedBoundary
