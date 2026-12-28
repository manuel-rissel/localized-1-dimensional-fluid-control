module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FourierControl.LocalForward
public import FlowAnalysis.LocalPointSpanning
public import FlowAnalysis.NonlinearEnstrophy

/-! # A local velocity with nonzero constant curl of its nonlinear term -/

@[expose] public noncomputable section
namespace Planar.FourierControl
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.Fourier
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open PhysicalTranslatedControl (transportField)
open GlobalVectorCalculus (planarCurl)
open PhysicalStress (transport)
open LocalPointSpanning (streamField)
open PhysicalStress (directional)

theorem B_leray (u : SmoothField) :
    B u = PhysicalMeanZeroDensity.lerayField (transportField u u) := by
  apply RealSmoothSobolev.realize_injective 1
  rw [realize_B,PhysicalMeanZeroDensity.realize_lerayField]
  rfl

theorem curl_B (u : SmoothField) : planarCurl (B u) = planarCurl (transport u u) := by
  rw [B_leray]
  exact congrArg Subtype.val (AdjointScalar.curl_leray (transportField u u))

theorem curl_congr {u v : Plane → Plane} {z : Plane} (h : u =ᶠ[𝓝 z] v) :
    planarCurl u z = planarCurl v z := by
  have h₁ : (fun p => (u p).1) =ᶠ[𝓝 z] fun p => (v p).1 :=
    h.mono fun _ e => congrArg Prod.fst e
  have h₂ : (fun p => (u p).2) =ᶠ[𝓝 z] fun p => (v p).2 :=
    h.mono fun _ e => congrArg Prod.snd e
  simp only [planarCurl,directional,h₁.fderiv_eq,h₂.fderiv_eq]

theorem curl_translate (a : Plane) (u : SmoothField) (z : Plane) :
    planarCurl (PhysicalTranslation.translate a u) z = planarCurl u (z-a) := by
  change planarCurl (fun p => u.val (p-a)) z = _
  simp only [planarCurl,directional]
  rw [fderiv_comp_sub (f := fun q => (u.val q).2), fderiv_comp_sub (f := fun q => (u.val q).1)]

theorem curl_zero_on {u : SmoothField} {z : Plane} (h : u.val =ᶠ[𝓝 z] fun _ => 0) :
    planarCurl (B u) z = 0 := by
  rw [curl_B]
  have he : transport u u =ᶠ[𝓝 z] fun _ => 0 :=
    h.mono fun x hx => by rw [transport,hx,map_zero]
  rw [curl_congr he]
  simp [planarCurl,directional]

def jet (p : Plane) : ℝ := p.1^3 - p.2

theorem stream_jet (p : Plane) : streamField jet p = (1,3*p.1^2) := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 3).fun_sub (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  unfold streamField directional jet
  rw [hd.fderiv]
  simp

theorem jet_transport (p : Plane) : transport (streamField jet) (streamField jet) p =
    (0,6*p.1) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) p).prodMk
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).const_mul (3:ℝ))
  rw [transport,show streamField jet = _ from funext stream_jet,hd.fderiv]
  ext <;> simp
  ring

/-- A stream function cubic in one variable and affine in the other
gives constant nonzero curl of the projected convection on its core. -/
theorem jet_curl (p : Plane) :
    planarCurl (transport (streamField jet) (streamField jet)) p = 6 := by
  rw [show transport (streamField jet) (streamField jet) = _ from funext jet_transport]
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (6:ℝ)
  simp only [planarCurl,directional,hd.fderiv]
  simp

theorem transport_near {p : Plane} {u : SmoothField}
    (h : u.val =ᶠ[𝓝 p] fun q => streamField jet (q-p)) :
    transport u u =ᶠ[𝓝 p] fun q => transport (streamField jet) (streamField jet) (q-p) := by
  filter_upwards [h.eventuallyEq_nhds] with q hq
  rw [transport,transport,hq.fderiv_eq,hq.eq_of_nhds,fderiv_comp_sub]

theorem curl_jet_near {p : Plane} {u : SmoothField}
    (h : u.val =ᶠ[𝓝 p] fun q => streamField jet (q-p)) :
    planarCurl (B u) =ᶠ[𝓝 p] fun _ => 6 := by
  rw [curl_B]
  filter_upwards [(transport_near h).eventuallyEq_nhds] with q hq
  rw [curl_congr hq,← jet_curl (q-p)]
  let v := transport (streamField jet) (streamField jet)
  change planarCurl (fun z => v (z-p)) q = planarCurl v (q-p)
  simp only [planarCurl,directional]
  rw [fderiv_comp_sub (f := fun a => (v a).2),fderiv_comp_sub (f := fun a => (v a).1)]

end Planar.FourierControl
