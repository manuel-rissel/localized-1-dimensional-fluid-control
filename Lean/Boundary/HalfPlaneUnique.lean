module
public import Boundary.Cayley
public import Boundary.DiscUniqueness
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Uniqueness of bounded harmonic functions on the upper half-plane

Centre the inverse Cayley map at the evaluation point. It takes the unit
circle, except for the point corresponding to infinity, to the real line.
The disc uniqueness theorem requires no limit at this exceptional point.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set Filter Metric Complex InnerProductSpace
open scoped Topology

/-- Locally a harmonic function is the real part of a holomorphic function,
so analytic changes of variable preserve harmonicity. -/
theorem harmonic_comp {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (g z)) (hg : AnalyticAt ℂ g z) :
    HarmonicAt (f ∘ g) z := by
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hf.eventually
  obtain ⟨F, hF, he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := f) (fun _ hu ↦ hB hu)
  apply (harmonicAt_congr_nhds _).mp (((hF _ (mem_ball_self hr)).comp hg).harmonicAt_re)
  filter_upwards [hg.continuousAt.eventually (ball_mem_nhds (g z) hr)] with u hu using he hu

private lemma uncayley_circle {w : ℂ} (hw : ‖w‖ = 1) : (uncayley 1 w).im = 0 := by
  have he := Complex.sq_norm_sub_sq_re w
  rw [hw] at he
  simp [uncayley, Complex.div_re]
  rw [← add_div, show (1 + w.re) * (1 - w.re) + -(w.im * w.im) = 0 by nlinarith, zero_div]

/-- The vanishing boundary trace determines a bounded harmonic function on
the upper half-plane without an extra hypothesis at infinity. -/
theorem upper_unique {f : ℂ → ℝ} (hh : HarmonicOnNhd f {z : ℂ | 0 < z.im})
    (hb : ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ C)
    (ht : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 0))
    (z : ℂ) (hz : 0 < z.im) : f z = 0 := by
  let g := fun w : ℂ ↦ (z.re : ℂ) + (z.im : ℂ) * uncayley 1 w
  have h₀ : g 0 = z := by simp [g, uncayley]
  have hm : MapsTo g (ball 0 1) {u : ℂ | 0 < u.im} := by
    intro w hw
    change 0 < (g w).im
    simp only [g, add_im, ofReal_im, zero_add, im_ofReal_mul]
    exact mul_pos hz (cayley_inverse (w := 1) (by simp) hw).1
  have ha {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ g w := by
    have hd : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    unfold g uncayley
    fun_prop
  suffices (f ∘ g) 0 = 0 by rwa [Function.comp_apply, h₀] at this
  apply disc_unique
  · intro w hw
    have hn : w ≠ 1 := fun he ↦ by simp [he] at hw
    exact harmonic_comp (hh _ (hm hw)) (ha hn)
  · obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun _ hw ↦ hC _ (hm hw)⟩
  · intro w hw hn
    have he : g w = ((g w).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [ofReal_im, g, add_im, im_ofReal_mul, uncayley_circle hw, mul_zero, add_zero]
    have hg := (ha hn).continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
    rw [he] at hg
    exact (ht _).comp hg

end LocalizedBoundary.HalfPlane
