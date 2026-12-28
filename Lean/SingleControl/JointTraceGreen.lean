module
public import SingleControl.JointTraceFlux

/-! # Green identity for the full vorticity-to-trace map -/
@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Joint
open Metric Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Planar.Interior.Tests
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ D : Set Plane} {ι : Type} {x : ι → Plane} {r : ℝ}

variable {dom : Domain Ω Γ} {G : WallGeometry Ω} {K : Scalar Ω →L[ℝ] WallL2}

theorem trace_eq (hk : WallTraceExtension G K) (u : tests dom D) :
    K (curl Ω u.val) = τ G u := by
  refine Lp.ext ((hk (smooth u) (zero_boundary u) ?_).trans (τ_ae G u).symm)
  filter_upwards [(represents u).2.2.2,ae_restrict_mem dom.isOpen.measurableSet] with x hx hxΩ
  exact hx.symm.trans (laplacian u x hxΩ).symm

theorem pairing (dom : Domain Ω Γ) (hg : WallFlux Ω G.γ)
    (hk : WallTraceExtension G K) {p : Four} (hp : p.radial = 0)
    (z : Scalar Ω) : ⟪p.scalar dom,z⟫_ℝ = ⟪affineTrace G p,K z⟫_ℝ := by
  let A := innerSL ℝ (p.scalar dom)
  let B := (innerSL ℝ (affineTrace G p)).comp K
  suffices A = B from DFunLike.congr_fun this z
  apply ContinuousLinearMap.ext
  refine congrFun ((SmoothTrace.dense dom.isOpen).equalizer A.continuous B.continuous ?_)
  funext w
  obtain ⟨f,hf,hz⟩ := w.property
  obtain ⟨v,hv,hw,h,_⟩ := dom.smooth_stream hf hz
  have he : ⇑w.val =ᵐ[volume.restrict Ω] planarLap v := by
    filter_upwards [hz,ae_restrict_mem dom.isOpen.measurableSet] with x hx hxΩ
    exact hx.trans (h x hxΩ).symm
  change ⟪p.scalar dom,w.val⟫_ℝ = ⟪affineTrace G p,K w.val⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) ((hg _ (smooth_flux p hv)).trans (integral_congr_ae ?_))
  · filter_upwards [p.coe_scalar dom,he] with x hx he'
    rw [div_flux hp hv,Real.inner_apply,hx,he']
  filter_upwards [(weight_mem G p).coeFn_toLp,hk hv hw he] with t ht hz'
  change affineTrace G p t = _ at ht
  rw [wall_flux G p hw,Real.inner_apply,ht,hz']

end SingleControl.InteriorBridge.Joint

