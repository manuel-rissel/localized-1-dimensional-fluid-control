module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.NonlinearEnstrophy
public import FlowAnalysis.PhysicalQuadratic

/-! # Differential identities in (4.4)

The stress and curl identities are pointwise. The directional derivative
of the projected nonlinearity takes values in each periodic Sobolev space,
in the unit-cell coordinates of the Euler return proof.
-/
@[expose] public noncomputable section
namespace Planar.Linearised
open FlowAnalysis PhysicalStress Periodization CoreTransportSobolev PhysicalQuadratic
open GlobalVectorCalculus (planarCurl)
open LinearizedVorticity (scalarTransport projectedMixedPhysical)
open scoped ContDiff
local notation "P" => ℝ × ℝ
set_option maxHeartbeats 1400000

theorem stress_curl_polarization {u v : P → P} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hdu : ∀ x, divergence u x = 0) (hdv : ∀ x, divergence v x = 0) :
    stressDivergence (mixedStress u v) = physicalMixed u v ∧
    planarCurl (transport u u) = scalarTransport u (planarCurl u) ∧
    planarCurl (stressDivergence (mixedStress u v)) =
      scalarTransport u (planarCurl v) + scalarTransport v (planarCurl u) := by
  have he : stressDivergence (mixedStress u v) = physicalMixed u v :=
    funext fun p => mixedStress_divergence_of_solenoidal (hu.differentiable (by simp) p)
      (hv.differentiable (by simp) p) (hdu p) (hdv p)
  rw [he]
  exact ⟨rfl,funext (NonlinearEnstrophy.curl_transport_self u hu hdu),
    funext (LinearizedVorticity.planarCurl_physicalMixed_of_solenoidal hu hv hdu hdv)⟩

variable {u v : P → P} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
  (hup : ∀ p n, u (p + shift 1 n) = u p) (hvp : ∀ p n, v (p + shift 1 n) = v p)

theorem convection_first_variation (m : ℕ) :
    HasDerivAt (fun r : ℝ => selfConvection m (fun x => u x + r • v x)
      (hu.add (contDiff_const.fun_smul hv)) (fun p n => by rw [hup,hvp]))
      (projectedMixed m u v hu hv hup hvp) 0 := by
  let A := selfConvection m u hu hup
  let B := projectedMixed m u v hu hv hup hvp
  let C := selfConvection m v hv hvp
  have he (r : ℝ) : selfConvection m (fun x => u x + r • v x)
      (hu.add (contDiff_const.fun_smul hv)) (fun p n => by rw [hup,hvp]) =
      A + r • B + r ^ 2 • C := by
    simpa only [one_smul,one_pow,one_mul] using selfConvection_smul_add m u v hu hv hup hvp 1 r
  simp_rw [he]
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).smul_const C)
  simp [Pi.add_def] at hd
  exact hd

theorem projected_first_variation (hdu : ∀ x, divergence u x = 0) (hdv : ∀ x, divergence v x = 0) :
    planarCurl (projectedMixedPhysical u v hu hv hup hvp) =
      planarCurl (stressDivergence (mixedStress u v)) := by
  rw [(stress_curl_polarization hu hv hdu hdv).2.2]
  exact funext (LinearizedVorticity.planarCurl_projectedMixedPhysical u v hu hv hup hvp hdu hdv)

end Planar.Linearised
