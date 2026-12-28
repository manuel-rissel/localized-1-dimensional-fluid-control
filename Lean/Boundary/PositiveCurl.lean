module
public import Boundary.CurlPath

/-!
# Vorticity at positive times

The almost-everywhere velocity representative supplies strong initial
data at some time before any prescribed positive time. Restarting there
gives a continuous vorticity on the entire remaining closed interval.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter

structure PositiveCurl {Ω : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}
    (a : EnergyVelocity Ω ν T x F) (s : ℝ) where
  z : ℝ → Scalar Ω
  G : ℝ → H Ω
  continuous : ContinuousOn z (Icc s T)
  value : ∀ t ∈ Icc s T, ∀ v : X Ω, val Ω v = a.U t → curl Ω v = z t
  strong : ∀ t ∈ Icc s T, ∃ v : X Ω, val Ω v = a.U t
  agrees : z =ᵐ[volume.restrict (Icc s T)] fun t => curl Ω (a.w t)
  gradient : ∀ᵐ t ∂volume.restrict (Icc s T), DirichletGraph (z t) (G t)
  dissipation : MemLp G 2 (volume.restrict (Icc s T))

namespace EnergyVelocity
variable {Ω Γ : Set Plane} {ν T : ℝ} {x : H Ω} {F : ℝ → H Ω}

theorem after (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ) (he : StrongEvolution Ω ν)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) {s : ℝ} (hs : s ∈ Ico 0 T)
    (v : X Ω) (hv : val Ω v = a.U s) :
    ∃ b : EnergyVelocity Ω ν (T-s) (a.U s) (fun t => F (s+t)),
      b.U = (fun t => a.U (s+t)) ∧ b.w = (fun t => a.w (s+t)) ∧ Nonempty (CurlPath b) := by
  obtain ⟨b,hb,hw⟩ := a.restart h hf (Ico_subset_Icc_self hs)
  have hf' : MemLp (fun t => F (s+t)) 2 (volume.restrict (Icc 0 (T-s))) :=
    (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hs.1))).comp_measurePreserving
      (restart_measure s T)
  have he' := he (T-s) (sub_pos.mpr hs.2) v _ hf'
  rw [hv] at he'
  exact ⟨b,hb,hw,he' b⟩

theorem positive (a : EnergyVelocity Ω ν T x F) (h : Domain Ω Γ) (he : StrongEvolution Ω ν)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    Nonempty (PositiveCurl a s) := by
  have hp : volume (Ioo 0 s) ≠ 0 := by
    rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff, sub_zero]
    exact hs.1
  have hs' : Ioo 0 s ⊆ Icc 0 T := fun _ ht => ⟨ht.1.le,ht.2.le.trans hs.2⟩
  obtain ⟨r,hr,har⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae_restrict_of_subset hs' a.agrees)
  obtain ⟨b,hb,_,⟨p⟩⟩ := a.after h he hf (show r ∈ Ico 0 T from
    ⟨hr.1.le,hr.2.trans_le hs.2⟩) (a.w r) har.symm
  have hμ : MeasurePreserving (fun t => t-r) (volume.restrict (Icc r T))
      (volume.restrict (Icc 0 (T-r))) := by
    have ht : (fun t => t-r) ⁻¹' Icc 0 (T-r) = Icc r T := by
      ext t
      simp only [mem_preimage,mem_Icc, sub_nonneg,sub_le_sub_iff_right]
    rw [← ht]
    exact (measurePreserving_sub_right volume r).restrict_preimage measurableSet_Icc
  have hsub : Icc s T ⊆ Icc r T := Icc_subset_Icc_left hr.2.le
  have hm : MapsTo (fun t => t-r) (Icc s T) (Icc 0 (T-r)) :=
    fun _ ht => ⟨sub_nonneg.mpr (hr.2.le.trans ht.1),(sub_le_sub_iff_right r).mpr ht.2⟩
  have hU (t : ℝ) : b.U (t-r) = a.U t := by
    rw [hb]
    simp
  refine ⟨⟨fun t => p.z (t-r),fun t => p.G (t-r),
    p.continuous.comp (continuous_id.sub continuous_const).continuousOn hm,
    fun t ht v hv => p.value _ (hm ht) v (hv.trans (hU t).symm),
    fun t ht => by rw [← hU t]; exact p.strong _ (hm ht), ?_, ?_,
    (p.dissipation.comp_measurePreserving hμ).mono_measure (Measure.restrict_mono_set _ hsub)⟩⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1.le) a.agrees] with t ht ha
    exact (p.value _ (hm ht) _ (ha.symm.trans (hU t).symm)).symm
  · exact ae_restrict_of_ae_restrict_of_subset hsub (hμ.quasiMeasurePreserving.ae p.gradient)

end EnergyVelocity
end LocalizedBoundary
