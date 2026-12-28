module

public import Boundary.Free
public import Boundary.EnergyVelocity

/-!
# Control of the mixed term in the free evolution

The inverse curl operator turns the integrated curl estimate into the
strong velocity bound. The uniform kinetic estimate supplies the bounded
factor in the mixed term, leaving two L² factors. These arguments also
apply on a smaller time interval, without choosing any pointwise H¹
representative of a velocity at the endpoints.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter

variable {Ω : Set Plane} {J : Set ℝ} {C A e : ℝ} {d : ℝ → X Ω} {Z : ℝ → ℝ}
local notation "μ" => volume.restrict J

namespace Free

theorem mixed_integrable (hv : ∀ᵐ t ∂μ, ‖val Ω (d t)‖^2 ≤ C * e)
    (hd : MemLp d 2 μ) (hZ : MemLp Z 2 μ) :
    IntegrableOn (mixed d Z) J := by
  have hu : MemLp (fun t => val Ω (d t)) 2 μ := hd.continuousLinearMap_comp (val Ω)
  have hi : MemLp (fun t => ‖val Ω (d t)‖ * ‖d t‖) 2 μ := by
    apply hd.norm.of_le_mul (c := Real.sqrt (C*e))
      (hu.norm.aestronglyMeasurable.mul hd.norm.aestronglyMeasurable)
    filter_upwards [hv] with t ht
    change ‖‖val Ω (d t)‖ * ‖d t‖‖ ≤ Real.sqrt (C*e) * ‖‖d t‖‖
    rw [norm_mul,norm_norm,norm_norm]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ht) (norm_nonneg (d t))
  exact hi.integrable_mul hZ

/-- Recover the strong time integral of the difference from dissipation. -/
theorem integrated_reconstruction (hc : Function.Bijective (curl Ω)) (hd : MemLp d 2 μ) :
    (∫ t in J, ‖d t‖^2) ≤ ‖(reconstruction hc).toContinuousLinearMap‖^2 *
      (∫ t in J, ‖curl Ω (d t)‖^2) := by
  let R := (reconstruction hc).toContinuousLinearMap
  have hcurl : MemLp (fun t => curl Ω (d t)) 2 μ :=
    hd.continuousLinearMap_comp (curl Ω)
  have hi := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hj := (memLp_two_iff_integrable_sq_norm hcurl.aestronglyMeasurable).mp hcurl
  rw [← integral_const_mul]
  apply integral_mono hi (hj.const_mul (‖R‖^2))
  intro t
  have he : R (curl Ω (d t)) = d t := reconstruction_curl hc _
  have hb : ‖d t‖ ≤ ‖R‖ * ‖curl Ω (d t)‖ :=
    (congrArg norm he).symm.le.trans (R.le_opNorm _)
  change ‖d t‖^2 ≤ ‖R‖^2 * ‖curl Ω (d t)‖^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem difference_of_bounds (hc : Function.Bijective (curl Ω))
    (hC : 0 ≤ C) (he : 0 ≤ e) (hv : ∀ᵐ t ∂μ, ‖val Ω (d t)‖^2 ≤ C * e)
    (hd : MemLp d 2 μ) (hcurl : (∫ t in J, ‖curl Ω (d t)‖^2) ≤ A * e)
    (hA : 0 ≤ A) (hZ : MemLp Z 2 μ) (hZ_energy : (∫ t in J, (Z t)^2) ≤ C) :
    Difference J (C + ‖(reconstruction hc).toContinuousLinearMap‖^2 * A) e d Z := by
  let B := ‖(reconstruction hc).toContinuousLinearMap‖^2 * A
  have hb : 0 ≤ B := mul_nonneg (sq_nonneg _) hA
  have hc' : C ≤ C+B := le_add_of_nonneg_right hb
  refine ⟨hC.trans hc',he,?_,(memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd,
    ?_,(memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mp hZ,hZ_energy.trans hc',
    mixed_integrable hv hd hZ⟩
  · exact hv.mono (fun _ ht => ht.trans (mul_le_mul_of_nonneg_right hc' he))
  · apply (integrated_reconstruction hc hd).trans
    apply (mul_le_mul_of_nonneg_left hcurl (sq_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) he

end Free

/-- Form the appendix difference estimate directly from kinetic bounds on
the continuous velocity paths and integrated bounds on their curls. -/
theorem EnergyVelocity.difference_of_bounds {ν T : ℝ} {x y : H Ω} {F G : ℝ → H Ω}
    (u : EnergyVelocity Ω ν T x F) (v : EnergyVelocity Ω ν T y G)
    (hc : Function.Bijective (curl Ω)) (hJ : J ⊆ Icc 0 T)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hv : ∀ᵐ t ∂μ, ‖u.U t - v.U t‖^2 ≤ C * e)
    (hcurl : (∫ t in J, ‖curl Ω (u.w t) - curl Ω (v.w t)‖^2) ≤ A * e)
    (hA : 0 ≤ A) (hZ : MemLp Z 2 μ) (hZ_energy : (∫ t in J, (Z t)^2) ≤ C) :
    Free.Difference J (C + ‖(reconstruction hc).toContinuousLinearMap‖^2 * A) e
      (fun t => u.w t - v.w t) Z := by
  have hd : MemLp (fun t => u.w t - v.w t) 2 μ :=
    (u.energy.sub v.energy).mono_measure (Measure.restrict_mono_set _ hJ)
  apply Free.difference_of_bounds hc hC he _ hd _ hA hZ hZ_energy
  · filter_upwards [hv,ae_restrict_of_ae_restrict_of_subset hJ u.agrees,
      ae_restrict_of_ae_restrict_of_subset hJ v.agrees] with t ht hu hv'
    rw [map_sub,← hu,← hv']
    exact ht
  · simpa only [map_sub] using hcurl

end LocalizedBoundary
