module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FlowSobolevGenerator
public import FlowAnalysis.RealCurl
public import FlowAnalysis.LinearizedVorticityCoupling

@[expose] public section

/-!
# The exact curl of the actual projected linearized velocity operator

The projected mixed velocity field is defined by the already constructed
physical Helmholtz projection. Its curl is proved equal to the sum of actual
transport of vorticity and the zeroth-order vorticity coupling. Its mean
vanishes for solenoidal inputs. These identities prepare direct reconstruction
of a Sobolev velocity derivative from the constructed scalar evolution.
-/

noncomputable section

namespace FlowAnalysis.LinearizedVorticityOperator

open RealSmoothSobolev PeriodicForwardFlow CoreTransportSobolev LinearizedVorticity
open PhysicalStress GlobalVectorCalculus PhysicalMean

abbrev Plane := ℝ × ℝ

def background (U : SmoothField) : Field := ⟨U, smooth U, periodic U⟩

def mixed (U v : SmoothField) : SmoothField :=
  ⟨projectedMixedPhysical U v (smooth U) (smooth v) (periodic U) (periodic v),
    projectedMixedPhysical_contDiff U v (smooth U) (smooth v) (periodic U) (periodic v),
    projectedMixedPhysical_periodic U v (smooth U) (smooth v) (periodic U) (periodic v)⟩

theorem realize_mixed (U v : SmoothField) (m : ℕ) :
    realize m (mixed U v) = projectedMixed m U v (smooth U) (smooth v) (periodic U) (periodic v) :=
  projectedMixedPhysical_planarSobolev m U v (smooth U) (smooth v) (periodic U) (periodic v)

theorem mixed_divergence (U v : SmoothField) (x : Plane) :
    divergence (mixed U v : Plane → Plane) x = 0 :=
  projectedMixedPhysical_divergence U v (smooth U) (smooth v) (periodic U) (periodic v) x

theorem mixed_mean_zero (U v : SmoothField)
    (hU : ∀ x, divergence (U : Plane → Plane) x = 0)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    physicalMean (mixed U v : Plane → Plane) = 0 := by
  apply (physicalMean_zero_iff 0 (mixed U v) (smooth (mixed U v)) (periodic (mixed U v))).mpr
  change TorusFourier.mean (realize 0 (mixed U v)).val = 0
  rw [realize_mixed]
  exact ActuatorMean.projectedMixed_mean_zero 0 U v (smooth U) (smooth v)
    (periodic U) (periodic v) hU hv

theorem generator_encoded_curl_apply (U v : SmoothField) (x : Plane) :
    (FlowSobolevGenerator.smoothGenerator (background U) (RealCurl.smoothOperator v)
      : Plane → Plane) x =
      (scalarTransport (U : Plane → Plane) (planarCurl (v : Plane → Plane)) x, 0) := by
  change fderiv ℝ (fun y => (planarCurl (v : Plane → Plane) y, (0 : ℝ))) x
    ((U : Plane → Plane) x) = _
  have hd := ((planarCurl_contDiff (smooth v)).differentiable (by simp) x).hasFDerivAt.prodMk
    (hasFDerivAt_const (0 : ℝ) x)
  rw [hd.fderiv]
  rfl

/-- This is the full linearized vorticity identity for the independently
defined projected velocity operator. -/
theorem curl_mixed (U v : SmoothField)
    (hU : ∀ x, divergence (U : Plane → Plane) x = 0)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) :
    RealCurl.smoothOperator (mixed U v) =
      FlowSobolevGenerator.smoothGenerator (background U) (RealCurl.smoothOperator v) +
        LinearizedVorticityCoupling.smoothOperator U v := by
  apply Subtype.ext
  funext x
  change (planarCurl (mixed U v : Plane → Plane) x, 0) = _
  rw [show ((FlowSobolevGenerator.smoothGenerator (background U)
        (RealCurl.smoothOperator v) + LinearizedVorticityCoupling.smoothOperator U v
        : SmoothField) : Plane → Plane) x =
      (FlowSobolevGenerator.smoothGenerator (background U) (RealCurl.smoothOperator v)
        : Plane → Plane) x +
        (LinearizedVorticityCoupling.smoothOperator U v : Plane → Plane) x from rfl,
    generator_encoded_curl_apply, LinearizedVorticityCoupling.smoothOperator_apply]
  apply Prod.ext
  · exact planarCurl_projectedMixedPhysical U v (smooth U) (smooth v)
      (periodic U) (periodic v) hU hv x
  · simp

end FlowAnalysis.LinearizedVorticityOperator
