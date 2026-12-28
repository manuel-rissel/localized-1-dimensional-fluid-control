module
public import Boundary.TangentJet
public import Boundary.Background
public import Boundary.CurlTrace
public import Boundary.ShiftMomentum
public import Boundary.WeakResidual

/-!
# Translation of vorticity and momentum to physical time

The time translation preserves Lebesgue measure on the open intervals.
The inverse curl recovers the continuous velocity at every time and the
energy jet almost everywhere. Thus the translated residual remains
integrable and its integral vanishes for the translated body force.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Spatial Set MeasureTheory
open scoped ContDiff

variable {Ω Γ : Set Plane} {ν D : ℝ}

theorem CurlPath.translated {x : X Ω} {F' : ℝ → H Ω}
    {a : EnergyVelocity Ω ν D (val Ω x) F'} (p : CurlPath a)
    (h : Domain Ω Γ) (_hD : 0 < D) (hf : MemLp F' 2 (volume.restrict (Icc 0 D)))
    (c : Chart Ω Γ) (b : ℝ) :
    ∃ G : Fin 2 → ℝ → Scalar Ω,
      (∀ i, MemLp (G i) 2 (volume.restrict (Ioo b (b+D)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b (b+D)),
        VorticityTrace c 0 (p.z (t-b)) (fun i => G i t)) ∧
      ∀ φ : Plane → Vec, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∀ x, divergence φ x = 0) →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo b (b+D) →
        let R := fun t => ∫ y in Ω, residual ν ((h.tangent (p.z (t-b))).val 0)
          (h.tangent (p.z (t-b))) (F' (t-b)) φ χ t y
        IntegrableOn R (Ioo b (b+D)) ∧ (∫ t in Ioo b (b+D), R t) = 0 := by
  have hμ : MeasurePreserving (fun t => t-b)
      (volume.restrict (Ioo b (b+D))) (volume.restrict (Ioo 0 D)) := by
    have he : (fun t => t-b) ⁻¹' Ioo 0 D = Ioo b (b+D) := by
      ext t
      simp only [mem_preimage,mem_Ioo,sub_pos,sub_lt_iff_lt_add,add_comm D b]
    rw [← he]
    exact (measurePreserving_sub_right volume b).restrict_preimage measurableSet_Ioo
  have hs : Ioo 0 D ⊆ Icc 0 D := Ioo_subset_Icc_self
  refine ⟨fun i t => component Ω i (p.G (t-b)), ?_, ?_, ?_⟩
  · intro i
    exact ((p.dissipation.continuousLinearMap_comp (component Ω i)).mono_measure
      (Measure.restrict_mono_set _ hs)).comp_measurePreserving hμ
  · filter_upwards [hμ.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hs p.gradient)] with t ht
    exact ht.vorticityTrace c
  intro φ hφ hk hφs hdiv χ hχ hc hχs R
  let ψ := fun r => χ (b+r)
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp (contDiff_const.add contDiff_id)
  have hkψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addLeft b)
  have hsψ : tsupport ψ ⊆ Ioo 0 D := by
    have ht : tsupport ψ ⊆ (fun r => b+r) ⁻¹' tsupport χ :=
      closure_minimal (fun _ h' => subset_tsupport χ h')
        ((isClosed_tsupport χ).preimage (continuous_const.add continuous_id))
    intro r hr
    obtain ⟨hl,hu⟩ := hχs (ht hr)
    exact ⟨by linarith, by linarith⟩
  let Q := fun r => ∫ y in Ω, residual ν (a.U r) (tangentJet (a.w r)) (F' r) φ ψ r y
  have hm : IntegrableOn Q (Ioo 0 D) ∧ (∫ r in Ioo 0 D, Q r) = 0 :=
    (a.momentum h hf φ hφ hk hφs hdiv ψ hψ hkψ hsψ).2
  have he : R =ᵐ[volume.restrict (Ioo b (b+D))] fun t => Q (t-b) := by
    have hj : ∀ᵐ r ∂volume.restrict (Icc 0 D),
        (h.tangent (p.z r)).val 0 = a.U r ∧ h.tangent (p.z r) = tangentJet (a.w r) := by
      filter_upwards [p.agrees,ae_restrict_mem measurableSet_Icc] with r hr ht
      refine ⟨p.recover h r ht, ?_⟩
      rw [hr,Domain.tangent,reconstruction_curl]
    filter_upwards [hμ.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hs hj)] with t ht
    unfold R Q
    rw [ht.1,ht.2]
    simp only [Spatial.residual,ψ,deriv_comp_const_add,add_sub_cancel]
  exact ⟨(hμ.integrable_comp_of_integrable hm.1).congr he.symm,
    (integral_congr_ae he).trans ((hμ.integral_comp (measurableEmbedding_subRight b) Q).trans hm.2)⟩

end LocalizedBoundary
