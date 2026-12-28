module
public import SingleControl.AppendixEstimatesDrift

/-! Bounded assembly of the value and the two weak derivative fields
into the Sobolev graph. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open Planar.WallData (sample sample_ae restrictTo read_ae)
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
open SobolevSpace SobolevSpace.GraphSpace
open SingleControl.Wall.Kinetic
local notation "ρ" => volume.restrict (region Ω)

include dom in
theorem row (i : DerivIndex 2 1) :
    ∃ L : (Scalar Ω × H Ω) →L[ℝ] DerivLp 2 2 (region Ω),
      ∀ w : Graph Ω 1, ∀ u : Scalar Ω, ∀ G : H Ω,
      baseRepresentative w =ᵐ[ρ] ⇑u ∘ vectorEquiv.symm →
      ⇑(wkpGradientCLM w) =ᵐ[ρ] ⇑G ∘ vectorEquiv.symm → L (u,G) = w.val i := by
  let P := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ vectorEquiv.symm
    (inverse_volume dom.isOpen)).toContinuousLinearMap
  have he (u : Scalar Ω) : ⇑(P u) =ᵐ[ρ] ⇑u ∘ vectorEquiv.symm :=
    Lp.coeFn_compMeasurePreserving u (inverse_volume dom.isOpen)
  rcases i.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨j,rfl⟩
  · exact ⟨P.comp (ContinuousLinearMap.fst ℝ _ _),fun w u _ h _ =>
      Lp.ext ((he u).trans h.symm)⟩
  refine ⟨(P.comp (component Ω j)).comp (ContinuousLinearMap.snd ℝ _ _),
    fun w u G _ h => Lp.ext ?_⟩
  refine (he (component Ω j G)).trans ?_
  filter_upwards [h,wkpGradientCLM_apply_ae w,
    (inverse_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp (component_ae Ω j G)]
      with x hx hg hc
  rw [← hg j,hx]
  exact hc

theorem assemble :
    ∃ L : (Scalar Ω × H Ω) →L[ℝ] Graph Ω 1,
      ∀ u : Scalar Ω, ∀ G : H Ω, Interior u G → base dom 1 (L (u,G)) = u := by
  choose R hR using row dom
  let J := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : DerivIndex 2 1 =>
    DerivLp 2 2 (region Ω))).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi R)
  let P := (wkpSubmoduleOn 2 1 2 (region Ω)).orthogonalProjectionOnto
  refine ⟨P.comp J,fun u G h => ?_⟩
  obtain ⟨w,hw,hG⟩ := exists_of_weakGradient
    ((Lp.memLp u).comp_measurePreserving (inverse_volume dom.isOpen))
    (velocity_memLp dom.isOpen G) (h.weak dom.isOpen)
  have he : J (u,G) = w.val := by
    ext i : 1
    exact hR i w u G hw hG
  rw [ContinuousLinearMap.comp_apply,he,show P w.val = w from
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _]
  apply Lp.ext
  refine (base_ae dom w).trans ?_
  filter_upwards [(coord_volume dom.isOpen).quasiMeasurePreserving.ae_eq_comp hw] with x hx
  simpa only [Function.comp_apply,vectorEquiv.symm_apply_apply] using hx

end SingleControl.AppendixEstimates.Wall
