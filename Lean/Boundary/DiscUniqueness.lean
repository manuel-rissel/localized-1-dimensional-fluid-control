module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A single exceptional boundary point

The mean value on every concentric circle is the value at the origin.
As the radius increases to one, dominated convergence applies on the
open interval of angles. This removes exactly the possible exception at
the point 1, which will correspond to infinity in the half-plane.
-/

@[expose] public section

namespace LocalizedBoundary.HalfPlane

open InnerProductSpace Metric Set MeasureTheory Filter Real
open scoped Topology

/-- A bounded harmonic function with zero boundary limit except possibly
at the point 1 vanishes at the centre of the unit disc. -/
theorem disc_unique {f : ℂ → ℝ} (hh : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hb : ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C)
    (ht : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → Tendsto f (𝓝[ball (0 : ℂ) 1] z) (𝓝 0)) :
    f 0 = 0 := by
  obtain ⟨C,hC⟩ := hb
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have hmem {r : ℝ} (h : r ∈ Ioo 0 1) (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos h.1]
    exact h.2
  let g (r θ : ℝ) := f (circleMap 0 r θ)
  have hlim : Tendsto (fun r => ∫ θ in Ioo 0 (2 * π), g r θ) (𝓝[<] 1) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioo 0 (2 * π))) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (F := g) (f := fun _ => (0:ℝ)) (fun _ => C)
    · filter_upwards [hr] with r h
      exact (hh.continuousOn.comp_continuous (continuous_circleMap 0 r)
        (hmem h)).aestronglyMeasurable
    · filter_upwards [hr] with r h
      exact Eventually.of_forall fun θ => hC _ (hmem h θ)
    · exact integrable_const C
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hne : circleMap 0 1 θ ≠ 1 := by
        intro heq
        have he : circleMap 0 1 θ = circleMap 0 1 0 := by simp [heq,circleMap_zero]
        exact hθ.1.ne' (eq_of_circleMap_eq one_ne_zero
          (by rw [sub_zero,abs_of_pos hθ.1]; exact hθ.2) he)
      have hc : Continuous fun r => circleMap 0 r θ := by simp only [circleMap_zero]; fun_prop
      have hm : Tendsto (fun r => circleMap 0 r θ) (𝓝[<] 1)
          (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 θ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto 1).mono_left nhdsWithin_le_nhds,
          hr.mono fun _ h => hmem h θ⟩
      exact (ht _ (by simp [norm_circleMap_zero]) hne).comp hm
  have htend := hlim.const_smul (2 * π)⁻¹
  rw [smul_zero] at htend
  refine tendsto_nhds_unique ?_ htend
  apply tendsto_const_nhds.congr'
  filter_upwards [hr] with r h
  have hcl : HarmonicOnNhd f (closedBall (0 : ℂ) |r|) :=
    hh.mono (closedBall_subset_ball (by rw [abs_of_pos h.1]; exact h.2))
  rw [← hcl.circleAverage_eq, circleAverage_def,
    intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo]

end LocalizedBoundary.HalfPlane
