module
public import Boundary.CurlPath
public import Boundary.TimeRestart
public import Boundary.FinalInterval
public import Boundary.AdvectiveBound

/-!
# The mixed integral after a restart

On restarting in the second half of the interval, the transported
vorticity is the translated curl almost everywhere. Translation leaves
the integral on the remaining interval unchanged. Its integrand is
nonnegative, so the full second half gives a common bound.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary.Free
open Set MeasureTheory Spatial
variable {Ω : Set Plane} {ν T : ℝ} {x y : H Ω} {F : ℝ → H Ω}

theorem shift_mixed (a : EnergyVelocity Ω ν T x F) (b : EnergyVelocity Ω ν T y F)
    (s : ℝ) (hs : s ∈ Ioo (T/2) T)
    {y' : H Ω} {F' : ℝ → H Ω} {b' : EnergyVelocity Ω ν (T-s) y' F'}
    (q : CurlPath b') (hw : b'.w = fun t => b.w (s+t))
    (hz : MemLp (fun t => (scalarFour (curl Ω (b.w t)))^2) 2
      (volume.restrict (Ioo (T/2) T))) :
    (∫ t in Ioo 0 (T-s), mixed (fun r => a.w (s+r) - b.w (s+r))
      (fun r => (scalarFour (q.z r))^2) t) ≤
    ∫ t in Ioo (T/2) T, mixed (a.w-b.w) (fun r => (scalarFour (curl Ω (b.w r)))^2) t := by
  let m := mixed (a.w-b.w) (fun r => (scalarFour (curl Ω (b.w r)))^2)
  have hT : 0 ≤ T/2 := by linarith [hs.1,hs.2]
  have hsub : Ioo (T/2) T ⊆ Icc 0 T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hT)
  have hi : IntegrableOn m (Ioo (T/2) T) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (a.continuous.sub b.continuous)
    refine mixed_integrable (C := M) (e := M) ?_
      ((a.energy.sub b.energy).mono_measure (Measure.restrict_mono_set _ hsub)) hz
    apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [a.difference_agrees b,ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [← ht, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _ ht') 2
  calc
    _ = ∫ t in Ioo 0 (T-s), m (s+t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self q.agrees]
        with t ht
      rw [hw] at ht
      simp only [m,mixed,Pi.sub_apply,ht]
    _ = ∫ t in Ioo s T, m t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        (sub_nonneg.mpr hs.2.le),intervalIntegral.integral_comp_add_left,
        add_zero,add_sub_cancel,intervalIntegral.integral_of_le hs.2.le,
        integral_Ioc_eq_integral_Ioo]
    _ ≤ _ := by
      refine integral_mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo hs.1.le le_rfl))
        (ae_of_all _ fun t => ?_) hi
      unfold m mixed
      positivity

end LocalizedBoundary.Free
