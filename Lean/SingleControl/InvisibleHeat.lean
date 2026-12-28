module
public import SingleControl.InvisibleTrace
public import SingleControl.InvisibleRange

/-! # Scalar evolution of a Dirichlet mode of a weak heat solution -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open EndpointRank

theorem scalar_heat (hT : 0 < T) (b : ℝ) {z f : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 T)) (hf : Continuous f)
    (he : ∀ t ∈ Icc 0 T, z t = ∫ s in (0:ℝ)..t, f s - b*z s) :
    z T = ∫ s in (0:ℝ)..T, Real.exp (b*(s-T)) * f s := by
  let w := fun s => Real.exp (b*(s-T))
  have hw (s : ℝ) : HasDerivAt w (w s * b) s := by
    simpa [w] using (((hasDerivAt_id' s).sub_const T).const_mul b).exp
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have hc : ContinuousOn (fun t => f t - b*z t) (Icc 0 T) :=
    hf.continuousOn.sub (continuousOn_const.mul hz)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt z (f s - b*z s) s := by
    have hi : IntervalIntegrable (fun t => f t - b*z t) volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.1.le]
      exact hc.mono (Icc_subset_Icc_right hs.2.le)
    exact (intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) s hs)
      (hc.continuousAt (Icc_mem_nhds hs.1 hs.2))).congr_of_eventuallyEq
        (Eventually.mono (Icc_mem_nhds hs.1 hs.2) (fun t ht => he t ht))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hwc.continuousOn.mul hz) (fun s hs => show HasDerivAt (fun t => w t * z t) (w s * f s) s by
      convert (hw s).mul (hd s hs) using 1
      ring) ((hwc.mul hf).intervalIntegrable _ _)
  have hz0 : z 0 = 0 := by rw [he _ (left_mem_Icc.mpr hT.le),intervalIntegral.integral_same]
  simpa [w,hz0] using h.symm

theorem heat_mode (hT : 0 < T) (m : DirichletModes Ω) (i : m.ι)
    {F : Flux Ω T} {s : State Ω T} {f : ℝ → ℝ}
    (hs : Heat ν 0 F s) (hf : Continuous f) (he : ∀ᵐ t ∂τ, ⟪m.G i,F t⟫_ℝ = f t) :
    ⟪m.e i,s.1 ⟨T,right_mem_Icc.mpr hT.le⟩⟫_ℝ =
      ∫ t in (0:ℝ)..T, Real.exp (ν*m.l i*(t-T)) * f t := by
  obtain ⟨p,rfl⟩ := hs
  refine scalar_heat hT _ (z := fun t => ⟪m.e i,p.z t⟫_ℝ)
    (continuousOn_const.inner p.continuous) hf ?_
  intro t ht
  have hin : IntegrableOn (fun r => F r - ν • p.G r) (Icc 0 T) :=
    ((Lp.memLp F).sub (p.dissipation.const_smul ν)).integrable (by norm_num)
  have hsub : Ioc (0:ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hb := p.equation.graph (m.weak i).graph ht
  rw [p.initial,sub_zero,intervalIntegral.integral_of_le ht.1,← integral_inner (hin.mono_set hsub)] at hb
  rw [hb,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he,
    ae_restrict_of_ae_restrict_of_subset hsub p.gradient] with r hr hg
  rw [inner_sub_right,hr,real_inner_smul_right,mode_gradient m i hg,mul_assoc]

end SingleControl.Invisible
