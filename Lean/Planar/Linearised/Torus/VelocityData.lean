module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.ReconstructionMixed
public import Planar.Linearised.Torus.Smooth
public import Planar.Linearised.Torus.Velocity

/-! # Physical smoothness of velocity data implies smoothness of the graph curl

The scalar in the closed graph is identified with the actual planar curl
of the smooth lift. The time-dependent result works on the closed interval.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (SmoothField ofSmooth realize)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open Planar.Extras.TorusCurl (modes_ext isCurl_iff CurlModes period_ne)
open SobolevNorm VorticityFourier
open scoped ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

private theorem rescaled_curl_modes (z : SmoothField) :
    CurlModes (physical 1 (ofSmooth 1 (period • z)))
      (physical 0 (ofSmooth 0 (RealCurl.field z))) := by
  intro j
  unfold modes
  rw [physical_pullback, physical_pullback, RealSmoothSobolev.ofSmooth_coe,
    RealSmoothSobolev.ofSmooth_coe, (realize 1).map_smul]
  have h : realize 0 (RealCurl.field z) =
      SmoothVorticity.curlNat 0 (realize 1 z) := RealCurl.realize_field 0 z
  rw [h, SmoothVorticity.curlNat_fourier]
  change _ = (period : ℂ)⁻¹ • curlMultiplier j
    (TorusFourier.fourier (period • (realize 1 z).val) j)
  have he : period • (realize 1 z).val = (period : ℂ) • (realize 1 z).val :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) period _
  rw [he, map_smul, lp.coeFn_smul, Pi.smul_apply, map_smul, inv_smul_smul₀ period_ne]

theorem curl_ae {u : H1.State} (v : C(Torus,Plane)) (hv : IsSmooth v)
    (hu : toL2 v = H1.field u) :
    ∀ᵐ q ∂haar, H1.curl u q = planarCurl (lift v) (representative q) := by
  let b : PeriodGeometry.Field period :=
    ⟨lift v, hv, fun p n => congrArg v (PeriodGeometry.toTorus_shift period p n)⟩
  obtain ⟨z,hz⟩ := (PeriodGeometry.rescale period_pos).surjective b
  have hvz : lift v = (PeriodGeometry.rescale period_pos z : Plane → Plane) :=
    congrArg Subtype.val hz.symm
  have hm := ((isCurl_iff _ _).mp (H1.isCurl u)).2
  rw [← hu, rescaled_class v z hvz] at hm
  have he : encode (H1.curl u) = physical 0 (ofSmooth 0 (RealCurl.field z)) :=
    modes_ext (fun j => (hm j).trans (rescaled_curl_modes z j).symm)
  filter_upwards [encode_zero (H1.curl u), physical_ofSmooth_ae 0 (RealCurl.field z) 0]
    with q hq hp
  rw [he,hp] at hq
  rw [hvz,physical_curl]
  exact Complex.ofReal_injective hq.symm

def spatialCurl (v : C(Torus,Plane)) (hv : IsSmooth v) : C(Torus,ℝ) :=
  ⟨fun q => planarCurl (lift v) (representative q), by
    apply physical_quotient.isQuotientMap.continuous_iff.mpr
    refine (planarCurl_contDiff hv).continuous.congr (fun x => ?_)
    apply curl_descends v
    funext i
    fin_cases i <;> exact (Quotient.out_eq _).symm⟩

theorem spatialCurl_lift (v : C(Torus,Plane)) (hv : IsSmooth v) :
    scalarLift (spatialCurl v hv) = planarCurl (lift v) := by
  funext x
  apply curl_descends v
  funext i
  fin_cases i <;> exact Quotient.out_eq _

theorem smooth_curl {u : H1.State} (v : C(Torus,Plane)) (hv : IsSmooth v)
    (hu : toL2 v = H1.field u) : SmoothScalar (H1.curl u) := by
  refine ⟨spatialCurl v hv, ?_, ?_⟩
  · filter_upwards [curl_ae v hv hu] with q hq using hq.symm
  rw [spatialCurl_lift]
  exact planarCurl_contDiff hv

theorem smooth_curl_source {S : ℝ} {G : C(Time S,H1.State)} (v : ℝ → C(Torus,Plane))
    (hv : SmoothPath S v) (hG : ∀ t : Time S, toL2 (v t) = H1.field (G t)) :
    SmoothSource (H1.source G) := by
  classical
  let f : ℝ → C(Torus,ℝ) :=
    fun t => if ht : t ∈ Icc 0 S then spatialCurl (v t) (hv.slice ⟨t,ht⟩) else 0
  refine ⟨f, ?_, ?_⟩
  · intro t
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar (f t)).trans ?_
    dsimp only [f]
    rw [dite_eq_left t.property]
    filter_upwards [curl_ae (v t) (hv.slice t) (hG t)] with q hq using hq.symm
  · apply (Operators.curl_path hv).congr
    intro p hp
    dsimp only [f]
    rw [dite_eq_left hp.1, spatialCurl_lift]

end Planar.Linearised.Periodic
