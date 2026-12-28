module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropPaths

/-!
# The correction has zero mean

The reconstructed velocity is solenoidal and tangent to the boundary.
Pair it against the gradient of the compact vorticity representative.
The stream equation identifies this gradient with the coefficient of the
physical correction on the open domain.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

theorem correction_zero {Ω Γ D : Set Plane} {dom : Domain Ω Γ}
    (u : tests dom D) (C : Scalar Ω →L[ℝ] Scalar Ω)
    (hC : ∀ f : Scalar Ω, ⇑(C f) =ᵐ[volume.restrict Ω] fun x =>
      fderiv ℝ (planarLap (Tests.stream u)) x
        (vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective f) x)))
    (f : Scalar Ω) : (∫ x in Ω, C f x) = 0 := by
  have hz := (mem_solenoidal_iff Ω _).mp (val_mem Ω (reconstruction dom.curl_bijective f))
    (Tests.ζ u) (Tests.represents u).1 (Tests.represents u).2.1
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [hC f,ae_restrict_mem dom.isOpen.measurableSet] with x hx hΩ
  have he : planarLap (Tests.stream u) =ᶠ[𝓝 x] Tests.ζ u := by
    filter_upwards [dom.isOpen.mem_nhds hΩ] with y hy using Tests.laplacian u y hy
  rw [hx,he.fderiv_eq,FlowAnalysis.PhysicalStress.clm_apply_coordinates]
  simp [PiLp.inner_apply,Fin.sum_univ_two,vectorEquiv_symm_apply]

end Planar.Interior.Transport
