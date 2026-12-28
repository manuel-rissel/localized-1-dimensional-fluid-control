module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Statement
public import FlowAnalysis.LinearizedVorticity
public import FlowAnalysis.PhysicalQuadratic
public import FlowAnalysis.VortexTransport

/-! # Local stress and vorticity identities in (4.4)

The smooth extensions need only be solenoidal on the fluid domain.
Equality of the two transport formulas in an open neighborhood of an
interior point justifies taking their curl there. Continuity then gives
the same identity up to the boundary.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall

open Set Filter LocalizedBoundary FlowAnalysis
open LocalizedBoundary.Spatial (Plane)
open PhysicalStress (divergence directional transport stressDivergence mixedStress)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open CoreTransportSobolev (physicalMixed transport_contDiff)
open PhysicalQuadratic (transport_add_left transport_add_right transport_smul_left
  transport_smul_right)
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {u v : Plane → Plane}
set_option maxHeartbeats 500000

theorem stress_smooth (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (stressDivergence (mixedStress u v)) :=
  PhysicalStress.stressDivergence_contDiff (VortexTransport.mixedStress_contDiff hu hv)

private theorem curl_local {f g : Plane → Plane} {x : Plane} (h : f =ᶠ[𝓝 x] g) :
    planarCurl f x = planarCurl g x := by
  have h₁ : (fun y => (f y).1) =ᶠ[𝓝 x] fun y => (g y).1 :=
    h.mono (fun _ he => congrArg Prod.fst he)
  have h₂ : (fun y => (f y).2) =ᶠ[𝓝 x] fun y => (g y).2 :=
    h.mono (fun _ he => congrArg Prod.snd he)
  simp only [planarCurl,directional,h₁.fderiv_eq,h₂.fderiv_eq]

theorem stress_curl (dom : Domain Ω Γ) {u v : Plane → Plane}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ x ∈ Ω, divergence u x = 0) (hdv : ∀ x ∈ Ω, divergence v x = 0)
    (x : Plane) (hx : x ∈ Ω) :
    planarCurl (stressDivergence (mixedStress u v)) x =
      fderiv ℝ (planarCurl u) x (v x) + fderiv ℝ (planarCurl v) x (u x) := by
  have he : stressDivergence (mixedStress u v) =ᶠ[𝓝 x] physicalMixed u v := by
    filter_upwards [dom.isOpen.mem_nhds hx] with y hy
    exact PhysicalStress.mixedStress_divergence_of_solenoidal
      (hu.differentiable (by simp) y) (hv.differentiable (by simp) y) (hdu y hy) (hdv y hy)
  rw [curl_local he, LinearizedVorticity.planarCurl_physicalMixed hu hv,
    hdv x hx, hdu x hx, mul_zero, mul_zero, add_zero, add_zero, add_comm]
  rfl

theorem stress_curl_closure (dom : Domain Ω Γ) {u v : Plane → Plane}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ x ∈ Ω, divergence u x = 0) (hdv : ∀ x ∈ Ω, divergence v x = 0)
    (x : Plane) (hx : x ∈ closure Ω) :
    planarCurl (stressDivergence (mixedStress u v)) x =
      fderiv ℝ (planarCurl u) x (v x) + fderiv ℝ (planarCurl v) x (u x) := by
  have he : EqOn (planarCurl (stressDivergence (mixedStress u v)))
      (fun z => fderiv ℝ (planarCurl u) z (v z) + fderiv ℝ (planarCurl v) z (u z)) Ω :=
    fun z hz => stress_curl dom hu hv hdu hdv z hz
  exact he.closure (planarCurl_contDiff (stress_smooth hu hv)).continuous
    ((((planarCurl_contDiff hu).continuous_fderiv (by simp)).clm_apply hv.continuous).add
      (((planarCurl_contDiff hv).continuous_fderiv (by simp)).clm_apply hu.continuous)) hx

theorem transport_curl (hu : ContDiff ℝ ∞ u) (x : Plane) (hd : divergence u x = 0) :
    planarCurl (transport u u) x = fderiv ℝ (planarCurl u) x (u x) := by
  have h := LinearizedVorticity.planarCurl_physicalMixed hu hu x
  change planarCurl (fun z => transport u u z + transport u u z) x = _ at h
  rw [GlobalVectorCalculus.planarCurl_add (transport_contDiff hu hu) (transport_contDiff hu hu),
    hd, mul_zero, add_zero, add_zero, LinearizedVorticity.scalarTransport] at h
  linarith

/-- The derivative of the physical convection at a fluid point, before
applying the spatial Leray projection. -/
theorem stress_derivative (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Plane)
    (hdu : divergence u x = 0) (hdv : divergence v x = 0) :
    HasDerivAt (fun r : ℝ => transport (fun y => u y + r • v y) (fun y => u y + r • v y) x)
      (stressDivergence (mixedStress u v) x) 0 := by
  have du := hu.differentiable (by simp)
  have dv := hv.differentiable (by simp)
  have he (r : ℝ) :
      transport (fun y => u y + r • v y) (fun y => u y + r • v y) x =
      transport u u x + r • (transport u v x + transport v u x) + r ^ 2 • transport v v x := by
    have dr : Differentiable ℝ (fun y => r • v y) := dv.const_smul r
    rw [transport_add_left, transport_add_right du dr,
      transport_smul_left, transport_add_right du dr,
      transport_smul_right dv, transport_smul_right dv, smul_add, smul_add, smul_smul, pow_two]
    abel
  simp_rw [he]
  rw [PhysicalStress.mixedStress_divergence_of_solenoidal (du x) (dv x) hdu hdv]
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const (transport u v x + transport v u x)).const_add
    (transport u u x)).add (((hasDerivAt_id' (0:ℝ)).pow 2).smul_const (transport v v x))
  simpa [Pi.add_def] using hd

end Planar.Linearised.Wall
