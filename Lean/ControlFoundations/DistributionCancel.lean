module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionCancelBasic

/-!
# The scalar generator and its transpose

All pairings below are on actual smooth periodic functions. A scalar
functional acts on divergences by duality. Biot–Savart skew symmetry
then converts the adjoint coupling, supported at the vorticity of Y,
into the mean of the product of Y and the scalar test. No derivative
of the functional as a pointwise function is used.
-/

@[expose] public section
noncomputable section

namespace ControlFoundations.DistributionCancel

open Set FlowAnalysis RealSmoothSobolev TorusFourier PhysicalPhaseSpace
open PhysicalMean PhysicalMeanZeroDensity GlobalVectorCalculus LinearizedVorticity
open LinearizedProjectionBounds LinearizedVorticityOperator
open AdjointScalar AdjointSpatial DistributionSkew DistributionAffine

variable {ω : Set Torus} {ψ : scalars →ₗ[ℝ] ℝ} {l : Plane →ₗ[ℝ] ℝ}

/-- Curl of the homogeneous linearized Euler vector field, including
the case of a scalar with nonzero mean. -/
theorem generator (Y : SmoothField) (hY : Y ∈ solenoidalFields) (q : scalars) :
    curl (-mixed Y (velocity q)) =
      -(transport Y q + transport (velocity q) (curl Y)) := by
  rw [map_neg]
  congr 1
  apply Subtype.ext
  funext p
  rw [Submodule.coe_add,Pi.add_apply,transport_apply _ _ hY,transport_apply _ _ (velocity_div q)]
  have he : planarCurl (velocity q) =
      fun x => (q : Plane → ℝ) x - AdjointScalar.mean q := funext (curl_velocity q)
  have hm := planarCurl_projectedMixedPhysical Y (velocity q) (smooth _) (smooth _)
    (periodic _) (periodic _) hY (velocity_div q) p
  rw [he,scalarTransport,fderiv_fun_sub (q.property.1.differentiable (by simp) p) (differentiableAt_const _),
    (hasFDerivAt_const (AdjointScalar.mean q) p).fderiv, sub_zero] at hm
  exact hm

/-- The transpose of K applied to ζ∇ψ, evaluated on a scalar test. -/
def adjointCoupling (ζ : scalars) (ψ : scalars →ₗ[ℝ] ℝ) (q : scalars) : ℝ :=
  gradient ψ (product ζ (velocity q))

theorem transposed_generator (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (ψ : scalars →ₗ[ℝ] ℝ) (q : scalars) :
    ψ (curl (-mixed Y (velocity q))) =
      gradient ψ (product q Y) + adjointCoupling (curl Y) ψ q := by
  rw [generator _ hY,map_neg,map_add,neg_add]
  rfl

/-- On the support of ζ the derivative is constant. Applying each
skew-adjoint component of K therefore gives minus the slope on Kζ. -/
theorem coupling (ζ : scalars) (hs : scalarSupport ζ ⊆ ω) (hψ : Local ω ψ l) (q : scalars) :
    adjointCoupling ζ ψ q = -slope l (physicalMean (product q (velocity ζ))) := by
  rw [adjointCoupling,gradient_local hψ _ ((support_product _ _).trans hs),DistributionSkew.skew,map_neg]

theorem coupling_curl (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (hz : physicalMean Y = 0) (hs : scalarSupport (curl Y) ⊆ ω)
    (hψ : Local ω ψ l) (q : scalars) :
    adjointCoupling (curl Y) ψ q = -slope l (physicalMean (product q Y)) := by
  rw [adjointCoupling,gradient_local hψ _ ((support_product _ _).trans hs),
    skew_curl Y hY hz,map_neg]

/-- The tested scalar equation after cancellation of the adjoint coupling. -/
theorem cancellation_of_curl (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (hz : physicalMean Y = 0) (hs : scalarSupport (curl Y) ⊆ ω)
    (hψ : Local ω ψ l) (q : scalars) :
    ψ (curl (-mixed Y (velocity q))) =
      -ψ (transport Y q) - slope l (physicalMean (product q Y)) := by
  rw [transposed_generator _ hY,coupling_curl Y hY hz hs hψ,sub_eq_add_neg]
  rfl

theorem local_zero_of_curl (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (hz : physicalMean Y = 0) (hs : scalarSupport (curl Y) ⊆ ω)
    (hψ : Local ω ψ l) (q : scalars) (hq : scalarSupport q ⊆ ω) :
    ψ (curl (-mixed Y (velocity q))) = 0 := by
  rw [cancellation_of_curl Y hY hz hs hψ]
  exact sub_eq_zero.mpr (gradient_local hψ _ ((support_product q Y).trans hq))

theorem cancellation (h : SmoothField) (hs : support h ⊆ ω) (hz : physicalMean h = 0)
    (hψ : Local ω ψ l) (q : scalars) :
    ψ (curl (-mixed (lerayField h) (velocity q))) =
      -ψ (transport (lerayField h) q) - slope l (physicalMean (product q (lerayField h))) := by
  apply cancellation_of_curl _ (lerayField_divergence h) ((lerayField_mean h).trans hz) _ hψ
  rw [curl_leray]
  exact (scalarSupport_curl h).trans hs

theorem local_zero (h : SmoothField) (hs : support h ⊆ ω) (hz : physicalMean h = 0)
    (hψ : Local ω ψ l) (q : scalars) (hq : scalarSupport q ⊆ ω) :
    ψ (curl (-mixed (lerayField h) (velocity q))) = 0 := by
  rw [cancellation h hs hz hψ]
  exact sub_eq_zero.mpr (gradient_local hψ _ ((support_product _ _).trans hq))

theorem scaled_support (h : SmoothField) (hs : support h ⊆ ω) (a : ℝ) :
    scalarSupport (curl (a • lerayField h)) ⊆ ω := by
  rw [map_smul,curl_leray]
  refine Subset.trans ?_ ((scalarSupport_curl h).trans hs)
  change support (encode (a • curl h)) ⊆ support (encode (curl h))
  rw [map_smul]
  apply closure_mono
  intro q hq
  obtain ⟨p,rfl⟩ := LocalTorusForcing.toTorus_surjective q
  intro he
  apply hq
  change a • ((encode (curl h) : Plane → Plane) p) = 0
  change ((encode (curl h) : Plane → Plane) p) = 0 at he
  rw [he,smul_zero]

theorem scaled_mean (h : SmoothField) (hz : physicalMean h = 0) (a : ℝ) :
    physicalMean (a • lerayField h : SmoothField) = 0 := by
  have hm : AdjointMean.average (lerayField h) = 0 := (lerayField_mean h).trans hz
  change AdjointMean.average _ = 0
  rw [map_smul,hm,smul_zero]

theorem cancellation_scaled (h : SmoothField) (hs : support h ⊆ ω) (hz : physicalMean h = 0)
    (a : ℝ) (hψ : Local ω ψ l) (q : scalars) :
    ψ (curl (-mixed (a • lerayField h) (velocity q))) =
      -ψ (transport (a • lerayField h) q) -
        slope l (physicalMean (product q (a • lerayField h))) :=
  cancellation_of_curl _ (solenoidalFields.smul_mem _ (lerayField_divergence h))
    (scaled_mean h hz a) (scaled_support h hs a) hψ q

theorem local_zero_scaled (h : SmoothField) (hs : support h ⊆ ω) (hz : physicalMean h = 0)
    (a : ℝ) (hψ : Local ω ψ l) (q : scalars) (hq : scalarSupport q ⊆ ω) :
    ψ (curl (-mixed (a • lerayField h) (velocity q))) = 0 :=
  local_zero_of_curl _ (solenoidalFields.smul_mem _ (lerayField_divergence h))
    (scaled_mean h hz a) (scaled_support h hs a) hψ q hq

end ControlFoundations.DistributionCancel
