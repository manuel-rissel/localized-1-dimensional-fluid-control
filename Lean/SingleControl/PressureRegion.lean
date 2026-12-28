module
public import SingleControl.PressureInverse

/-! # Recovering the potential on a bounded smooth domain -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

theorem inverse_on_region (dom : Domain Ω Γ) :
    ∃ P : Spatial.Field Ω →L[ℝ] H¹(region Ω),
      (∀ F, (∫ x in region Ω, wkpBaseCoordinateCLM (P F) x) = 0) ∧
        ∀ u : H¹(region Ω), ∇ (P (∇ u)) = ∇ u := by
  have hg : HasContDiffGraphBoundary 2 (region Ω) := dom.graphBoundary
  obtain ⟨atlas,_,_⟩ := hg.exists_c1ExtensionAtlas (by norm_num)
    (region_open dom.isOpen) (region_bounded dom.bounded)
  obtain ⟨C,hc,h⟩ := exists_norm_subtractMean_le_finite_of_c1Domain (hΩ := atlas)
    (p := 2) (by norm_num) dom.region_simplyConnected.isPathConnected.isConnected
  have hp : ∀ U : H¹(region Ω), ‖subtractMean U‖ ≤ C * ‖∇ U‖ := by
    simp only [ENNReal.coe_ofNat] at h
    exact h
  obtain ⟨P,hP,hU⟩ := inverse_of_bound ⟨C,hc.le⟩ hp
  exact ⟨P,fun F => (wkpIntegralCLM_apply (P F)).symm.trans (hP F),hU⟩

theorem smooth_gradient {q : Vec → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q) :
    ∃ u : H¹(D), ⇑(∇ u) =ᵐ[volume.restrict D] euclidGrad q := by
  let v : H¹(D) := mkWkpSpaceOnOfContDiff q hq hk
  have hr (i : Fin 2) : ⇑(v.val (singleDerivIndex 2 i)) =ᵐ[volume.restrict D]
      (fun x => fderiv ℝ q x (EuclideanSpace.single i 1)) := by
    have h := mkWkpSpaceOnOfContDiff_apply_ae (Ω := D) (p := 2) q hq hk (singleDerivIndex 2 i)
    rw [singleDerivIndex_toList] at h
    exact h
  refine ⟨v,?_⟩
  filter_upwards [wkpGradientCLM_apply_ae v,ae_all_iff.mpr hr] with x hx he
  exact PiLp.ext (fun i => (hx i).trans (he i))

theorem smooth_pull (ho : IsOpen Ω) {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    (hk : HasCompactSupport q) :
    ∃ u : H¹(region Ω), pull ho (∇ u) = gradTest Ω q hq hk := by
  obtain ⟨u,h⟩ := smooth_gradient (D := region Ω) (hq.comp vectorEquiv.symm.contDiff)
    (hk.comp_homeomorph vectorEquiv.symm.toHomeomorph)
  refine ⟨u,Lp.ext ?_⟩
  filter_upwards [pull_ae ho (∇ u),(coord_volume ho).quasiMeasurePreserving.ae_eq_comp h,
    gradTest_ae Ω q hq hk] with x hx he hy
  exact hx.trans (he.trans ((grad_pull hq x).trans hy.symm))

end SingleControl.Pressure

