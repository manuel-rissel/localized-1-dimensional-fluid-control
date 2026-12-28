module
public import Planar.Linearised.WallBoundsEmbed
public import SingleControl.DriftCompareData

/-! The inverse curl on H¹, including nonzero vorticity traces. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open Planar.WallData (sample sample_ae restrictTo read_ae)
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "ν" => volume.restrict Ω

theorem continuous_values :
    ∃ R : Graph Ω 2 →L[ℝ] C(Planar.WallData.region dom,ℝ),
      ∀ v, sample dom 2 (R v) = base dom 2 v := by
  apply closed_lift (base dom 2) (sample dom 2) (sample_injective dom)
  intro U
  obtain ⟨g,hg,he⟩ := h2_continuous dom.isOpen dom.bounded (dom.smooth_graph 2) U
  refine ⟨restrictTo dom (hg.comp vectorEquiv.continuous),?_⟩
  exact Lp.ext ((read_ae dom (hg.comp vectorEquiv.continuous)).trans
    ((base_ae dom U).trans ((coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp he)).symm)

theorem sampled_component (i : Fin 2) :
    ∃ R : Graph Ω 1 →L[ℝ] C(Planar.WallData.region dom,ℝ),
      ∀ v, sample dom 2 (R v) = component Ω i (curlVelocity dom (base dom 1 v)) := by
  obtain ⟨S,hS⟩ := graph_biot (m := 1) (n := 2) dom (le_refl _) i
  obtain ⟨R,hR⟩ := continuous_values dom
  exact ⟨R.comp S,fun v => (hR _).trans (hS v)⟩

theorem bounded_velocity :
    ∃ L : Graph Ω 1 →L[ℝ] Lp Vec ⊤ ν, ∀ v, ⇑(L v) =ᵐ[ν] ⇑(curlVelocity dom (base dom 1 v)) := by
  obtain ⟨R,hR⟩ := sampled_component dom 0
  obtain ⟨S,hS⟩ := sampled_component dom 1
  let I := (vectorEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))
  let J := (vectorEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))
  let N := (I.compLeftContinuous ℝ (Planar.WallData.region dom)).comp R +
    (J.compLeftContinuous ℝ (Planar.WallData.region dom)).comp S
  refine ⟨(sample dom ⊤).comp N,fun v => ?_⟩
  let U := curlVelocity dom (base dom 1 v)
  have hi := sample_ae dom 2 (R v)
  have hj := sample_ae dom 2 (S v)
  rw [hR] at hi
  rw [hS] at hj
  filter_upwards [sample_ae dom ⊤ (N v),ae_restrict_mem dom.isOpen.measurableSet,hi,hj,
    component_ae Ω 0 U,component_ae Ω 1 U] with x hx hm hr hs h₁ h₂
  apply (hx hm).trans
  change vectorEquiv (R v _,0) + vectorEquiv (0,S v _) = U x
  rw [← hr hm,← hs hm,h₁,h₂,← map_add]
  apply vectorEquiv.symm.injective
  rw [vectorEquiv.symm_apply_apply]
  exact Prod.ext (add_zero _) (zero_add _)

end SingleControl.AppendixEstimates.Wall
