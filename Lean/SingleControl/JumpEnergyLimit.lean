module
public import SingleControl.JumpEnergyRoot

/-! # Sharp L¹ residual bound, independent of a lower bound on the error -/

@[expose] public noncomputable section
namespace SingleControl.JumpEnergy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {T t c δ : ℝ} {p q M R : ℝ → ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

theorem residual_bound (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hp : IntegrableOn p (Icc 0 T)) (hm : IntegrableOn M (Icc 0 T))
    (hr : IntegrableOn R (Icc 0 T)) (hm' : ∀ᵐ s ∂τ, 0 ≤ M s) (hr' : ∀ᵐ s ∂τ, 0 ≤ R s)
    (hq : ∀ t ∈ Icc 0 T, 0 ≤ q t) (hq' : ContinuousOn q (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, q t ^ 2 = c^2 + ∫ r in (0:ℝ)..t, p r)
    (hb : ∀ᵐ s ∂τ, p s ≤ 2 * (M s * q s^2 + R s * q s)) (ht : t ∈ Icc 0 T) :
    q t ≤ Real.exp (∫ s in (0:ℝ)..t, M s) * (c + ∫ s in (0:ℝ)..T, R s) := by
  have bound (δ : ℝ) (hδ : 0 < δ) :
      Real.sqrt (q t^2 + δ) ≤ Real.exp (∫ s in (0:ℝ)..t, M s) *
        (Real.sqrt (c^2 + δ) + ∫ s in (0:ℝ)..T, R s) := by
    refine gronwall_majorant (q := fun t => Real.sqrt (q t^2+δ))
      (((hq'.pow 2).add continuousOn_const).sqrt) hm hm' ?_ t ht
    intro s hs
    have hi : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hf := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) hi)
    have h := root_increment hs.1 hδ (hp.mono_set hi) (hm.mono_set hi) (hr.mono_set hi)
      (hm'.filter_mono hf) (hr'.filter_mono hf) (fun r hr => hq r (hi hr))
      (fun r hr => he r (hi hr)) (hb.filter_mono hf)
    have hw := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (hr'.filter_mono (ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr)
    linarith only [h,hw]
  have hl (a : ℝ) (ha : 0 ≤ a) :
      Tendsto (fun δ => Real.sqrt (a^2+δ)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have h : Continuous (fun δ => Real.sqrt (a^2+δ)) := by fun_prop
    simpa only [add_zero,Real.sqrt_sq ha] using
      (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto_of_tendsto (hl _ (hq _ ht)) (((hl c hc).add_const _).const_mul _)
    (eventually_mem_nhdsWithin.mono bound)

end SingleControl.JumpEnergy
