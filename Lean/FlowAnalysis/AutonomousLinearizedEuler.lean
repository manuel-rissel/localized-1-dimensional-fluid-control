module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.AutonomousVorticityDerivative
public import FlowAnalysis.AutonomousVelocity
public import FlowAnalysis.LinearizedVorticityOperator

@[expose] public section

/-!
# Actual autonomous full linearized Euler evolution for smooth initial velocity

The constructed characteristic series, its compatible Sobolev realizations,
the actual inverse flow, and the actual Biot--Savart reconstruction give
a genuine homogeneous velocity evolution. The physical velocity is smooth
in space at every time, and its time derivative in every actual H^m is the
negative full projected mixed convection. There is no supplied solution curve,
no assumed Euler existence theorem, and no bounded same-order transport
generator. The mean coordinate is retained throughout the construction.

The equation is asserted on [-1,0], the complete interval used by the return
clock. The auxiliary globally bounded smooth time extension is the identity
on a larger interval. Navier--Stokes solution theory is not used.
-/

noncomputable section

namespace FlowAnalysis.AutonomousLinearizedEuler

open Set RealSmoothSobolev CoreTransportSobolev PhysicalStress PhysicalMean
open AutonomousVorticityEvolution AutonomousVorticityCompatibility
open AutonomousVorticityDerivative AutonomousVelocity LinearizedVorticityOperator

abbrev Plane := ℝ × ℝ

/-- The actual Eulerian scalar derivative is the negative curl of the full
projected linearized velocity interaction. -/
theorem rhs_eq_neg_curl_mixed (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hmean : physicalMean (w : Plane → Plane) = 0)
    (hscalar : ∀ x, ((w : Plane → Plane) x).2 = 0) (t : ℝ) :
    smoothRhs U (eulerianField U w hdiv c t) c =
      -RealCurl.smoothOperator (mixed U (velocityField U w hdiv c t)) := by
  have hc : RealCurl.smoothOperator (velocityField U w hdiv c t) =
      eulerianField U w hdiv c t :=
    Subtype.ext (velocityField_physicalCurl U w hdiv c hmean hscalar t)
  have h := curl_mixed U (velocityField U w hdiv c t) hdiv
    (velocityField_divergence U w hdiv c t)
  rw [hc] at h
  rw [h]
  change -FlowSobolevGenerator.smoothGenerator (AutonomousVorticityEvolution.background U)
      (eulerianField U w hdiv c t) -
      LinearizedVorticityCoupling.smoothOperator U (velocityField U w hdiv c t) = _
  simp only [AutonomousVorticityEvolution.background,
    LinearizedVorticityOperator.background, neg_add, sub_eq_add_neg]

/-- Inverse curl reconstructs the velocity derivative because the actual
projected mixed interaction has both zero divergence and zero mean. -/
theorem biot_rhs_eq_neg_mixed (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hmean : physicalMean (w : Plane → Plane) = 0)
    (hscalar : ∀ x, ((w : Plane → Plane) x).2 = 0) (t : ℝ) :
    RealBiotSavart.smoothOperator (smoothRhs U (eulerianField U w hdiv c t) c) =
      -mixed U (velocityField U w hdiv c t) := by
  rw [rhs_eq_neg_curl_mixed U w hdiv c hmean hscalar t, map_neg]
  rw [SmoothVelocityHodge.biot_curl _ (mixed_divergence U _)
    (mixed_mean_zero U _ hdiv (velocityField_divergence U w hdiv c t))]

/-- The constructed velocity solves the full homogeneous equation as a
genuine derivative in the closed real Sobolev space. -/
theorem velocity_hasDerivAt_real (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hmean : physicalMean (w : Plane → Plane) = 0)
    (hscalar : ∀ x, ((w : Plane → Plane) x).2 = 0)
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (fun s => ofSmooth m (velocityField U w hdiv c s))
      (-ofSmooth m (mixed U (velocityField U w hdiv c t))) t := by
  have hd := ((RealBiotSavart.sameOrder m).hasFDerivAt.comp_hasDerivAt t
    (eulerianField_hasDerivAt U w hdiv m c ht)).add_const (constant m c)
  have he : (fun s => RealBiotSavart.sameOrder m
      (ofSmooth m (eulerianField U w hdiv c s)) + constant m c) =
      fun s => ofSmooth m (velocityField U w hdiv c s) := by
    funext s
    rw [ofSmooth_velocityField, ofSmooth_eulerianField]
  change HasDerivAt (fun s => RealBiotSavart.sameOrder m
      (ofSmooth m (eulerianField U w hdiv c s)) + constant m c)
      (RealBiotSavart.sameOrder m (ofSmooth m (smoothRhs U (eulerianField U w hdiv c t) c))) t at hd
  rw [he, RealBiotSavart.sameOrder_ofSmooth,
    biot_rhs_eq_neg_mixed U w hdiv c hmean hscalar t, map_neg] at hd
  exact hd

/-- The equation is the original actual Fourier Sobolev projected equation. -/
theorem velocity_hasDerivAt (U w : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (c : Plane) (hmean : physicalMean (w : Plane → Plane) = 0)
    (hscalar : ∀ x, ((w : Plane → Plane) x).2 = 0)
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (fun s => planarSobolev m (velocityField U w hdiv c s)
      (smooth _) (periodic _))
      (-projectedMixed m U (velocityField U w hdiv c t)
        (smooth U) (smooth _) (periodic U) (periodic _)) t := by
  have h := (ambient m).hasFDerivAt.comp_hasDerivAt t
    (velocity_hasDerivAt_real U w hdiv c hmean hscalar m t ht)
  simp only [Function.comp_def, ContinuousLinearMap.map_neg (ambient m), ambient_ofSmooth] at h
  rw [realize_mixed] at h
  simpa only [realize_apply] using h

/-- A specific actual homogeneous evolution selected from the input velocity. -/
def fromVelocity (U v : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0) (t : ℝ) : SmoothField :=
  velocityField U (RealCurl.smoothOperator v) hdiv (physicalMean v) t

theorem fromVelocity_initial (U v : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (hv : ∀ x, divergence (v : Plane → Plane) x = 0) : fromVelocity U v hdiv 0 = v :=
  velocityField_initial_from_velocity U v hdiv hv

theorem fromVelocity_divergence (U v : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0) (t : ℝ) (x : Plane) :
    divergence (fromVelocity U v hdiv t : Plane → Plane) x = 0 :=
  velocityField_divergence U _ hdiv _ t x

theorem fromVelocity_mean (U v : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0) (t : ℝ) :
    physicalMean (fromVelocity U v hdiv t : Plane → Plane) = physicalMean v :=
  velocityField_mean U _ hdiv _ t

theorem fromVelocity_continuous (U v : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0) (m : ℕ) :
    Continuous (fun t => planarSobolev m (fromVelocity U v hdiv t) (smooth _) (periodic _)) :=
  (ambient m).continuous.comp (velocityField_sobolev_continuous U _ hdiv _ m)

/-- A homogeneous solution is constructed for every
actual smooth periodic solenoidal initial field and smooth solenoidal background. -/
theorem fromVelocity_hasDerivAt (U v : SmoothField)
    (hdiv : ∀ x, divergence (U : Plane → Plane) x = 0)
    (_hv : ∀ x, divergence (v : Plane → Plane) x = 0)
    (m : ℕ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
    HasDerivAt (fun s => planarSobolev m (fromVelocity U v hdiv s) (smooth _) (periodic _))
      (-projectedMixed m U (fromVelocity U v hdiv t)
        (smooth U) (smooth _) (periodic U) (periodic _)) t :=
  velocity_hasDerivAt U (RealCurl.smoothOperator v) hdiv (physicalMean v)
    (SmoothVelocityHodge.curlField_mean_zero v) (fun _ => rfl) m t ht

end FlowAnalysis.AutonomousLinearizedEuler
