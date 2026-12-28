module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionCancelIntegral
public import ControlFoundations.DistributionAffine

/-!
# Mean and first moments of the nonlinear vorticity

A compact planar test φ is periodized to the scalar ζ. The velocity
Y = Kζ is periodic and need not be supported in the chart. The chart
integrals use the genuine compact product φY. After integration by parts
the periodic integration formula turns its moments into the skew pairing.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionNonlinear

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusFourier PhysicalPhaseSpace
open PhysicalMean LinearizedVorticity Periodization DistributionAffine2D
open AdjointScalar DistributionAffine DistributionCancel
open KillingRigidity (localTests testDerivative testOfSmoothCompact distributionDerivative_apply)
open PhysicalStress (directional directional_mul divergence)

abbrev Plane := ℝ × ℝ
variable {O : Set Plane}

def component (Y : SmoothField) (φ : localTests O) (b : Plane →L[ℝ] ℝ) : localTests O :=
  testOfSmoothCompact
    ((b.contDiff.comp (smooth Y)).mul ((φ : SchwartzMap Plane ℝ).smooth ⊤))
    φ.property.1.mul_left (tsupport_mul_subset_right.trans φ.property.2)

theorem component_apply (Y : SmoothField) (φ : localTests O) (b : Plane →L[ℝ] ℝ) (x : Plane) :
    (component Y φ b : SchwartzMap Plane ℝ) x =
      b ((Y : Plane → Plane) x) * (φ : SchwartzMap Plane ℝ) x := rfl

abbrev e₁ : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev e₂ : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Divergence of the compactly supported planar flux. -/
def advect (Y : SmoothField) (φ : localTests O) : localTests O :=
  testDerivative O (1,0) (component Y φ e₁) + testDerivative O (0,1) (component Y φ e₂)

theorem product_rule (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    {g : Plane → ℝ} {x : Plane} (hd : DifferentiableAt ℝ g x) :
    directional (fun p => ((Y : Plane → Plane) p).1 * g p) (1,0) x +
    directional (fun p => ((Y : Plane → Plane) p).2 * g p) (0,1) x =
      scalarTransport Y g x := by
  have h := (smooth Y).differentiable (by simp) x
  have hz := hY x
  unfold divergence at hz
  rw [directional_mul h.fst hd,directional_mul h.snd hd,scalarTransport_coordinates]
  linear_combination g x * hz

theorem advect_apply (Y : SmoothField) (hY : Y ∈ solenoidalFields)
    (φ : localTests O) (x : Plane) :
    (advect Y φ : SchwartzMap Plane ℝ) x = scalarTransport Y (φ : SchwartzMap Plane ℝ) x :=
  product_rule Y hY (φ : SchwartzMap Plane ℝ).differentiableAt

theorem advect_mean (Y : SmoothField) (φ : localTests O) :
    integralFunctional O (advect Y φ) = 0 := by
  rw [advect,map_add,DistributionAffine2D.integral_testDerivative_eq_zero,DistributionAffine2D.integral_testDerivative_eq_zero,zero_add]

theorem advect_moment (Y : SmoothField) (φ : localTests O) (b : Plane →L[ℝ] ℝ) :
    coordinateFunctional O b (advect Y φ) = -integralFunctional O (component Y φ b) := by
  have hm (v : Plane) (c : Plane →L[ℝ] ℝ) :
      coordinateFunctional O b (testDerivative O v (component Y φ c)) =
        -(b v * integralFunctional O (component Y φ c)) := by
    have he := LinearMap.congr_fun (distributionDerivative_coordinateFunctional O b v)
      (component Y φ c)
    rw [distributionDerivative_apply,LinearMap.smul_apply,smul_eq_mul] at he
    exact neg_eq_iff_eq_neg.mp he
  have hc : component Y φ b = b (1,0) • component Y φ e₁ + b (0,1) • component Y φ e₂ := by
    apply Subtype.ext
    ext x
    simp only [Submodule.coe_add,Submodule.coe_smul,add_apply,smul_apply,
      smul_eq_mul,component_apply]
    rw [show b ((Y : Plane → Plane) x) = b (1,0) * e₁ ((Y : Plane → Plane) x) +
      b (0,1) * e₂ ((Y : Plane → Plane) x) from coordinates b.toLinearMap _]
    ring
  rw [advect,map_add,hm,hm,hc,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_add]

theorem component_integral (φ : localTests O) (b : Plane →L[ℝ] ℝ) :
    integralFunctional O (component (velocity (per O φ)) φ b) = 0 := by
  let Y := velocity (per O φ)
  let f := (φ : SchwartzMap Plane ℝ)
  have he := PeriodizationUnfolding.integral_periodic_mul_eq_cell
    (fun p => b ((Y : Plane → Plane) p)) f (b.continuous.comp (smooth Y).continuous)
    (fun p k => congrArg b (periodic Y p k)) f.continuous φ.property.1 0 0
  change (∫ p, b ((Y : Plane → Plane) p) * f p) = 0
  rw [he,zero_add]
  refine Eq.trans ?_ (nonlinear_moment (per O φ) b.toLinearMap)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => mul_comm _ _)

/-- Both equalities in the first-moment identity, with any continuous
linear coordinate b, including either of the two coordinate projections. -/
theorem nonlinear_moments (φ : localTests O) (b : Plane →L[ℝ] ℝ) :
    let Y := velocity (per O φ)
    (∫ x, b x * scalarTransport Y (φ : SchwartzMap Plane ℝ) x) =
       -(∫ x, b ((Y : Plane → Plane) x) * (φ : SchwartzMap Plane ℝ) x) ∧
    (∫ x, b ((Y : Plane → Plane) x) * (φ : SchwartzMap Plane ℝ) x) = 0 := by
  let Y := velocity (per O φ)
  have he : scalarTransport Y (φ : SchwartzMap Plane ℝ) =
      ((advect Y φ : SchwartzMap Plane ℝ) : Plane → ℝ) :=
    funext fun x => (advect_apply Y (velocity_div _) φ x).symm
  refine ⟨?_,component_integral φ b⟩
  rw [he]
  exact advect_moment Y φ b

theorem per_component (Y : SmoothField) (φ : localTests O) (b : Plane →L[ℝ] ℝ) :
    (per O (component Y φ b) : Plane → ℝ) =
      fun x => b ((Y : Plane → Plane) x) * (per O φ : Plane → ℝ) x := by
  funext x
  exact PeriodizationUnfolding.periodize_mul_periodic (fun p => b ((Y : Plane → Plane) p))
    (φ : SchwartzMap Plane ℝ) (fun p k => congrArg b (periodic Y p k)) x

theorem per_advect (Y : SmoothField) (hY : Y ∈ solenoidalFields) (φ : localTests O) :
    per O (advect Y φ) = transport Y (per O φ) := by
  apply Subtype.ext
  funext x
  rw [advect,map_add,Submodule.coe_add,Pi.add_apply,per_derivative,per_derivative,
    testVector_curl,testVector_curl,per_component,per_component,transport_apply _ _ hY]
  exact product_rule Y hY ((per O φ).property.1.differentiable (by simp) x)

variable {ω : Set Torus} {ψ : scalars →ₗ[ℝ] ℝ} {l : Plane →ₗ[ℝ] ℝ}

/-- The three vanishing moments kill the entire local affine functional. -/
theorem vanishing (hO : IsOpen O) (hc : IsPreconnected O) (hn : O.Nonempty)
    (hsub : LocalTorusForcing.toTorus '' O ⊆ ω) (h : Local ω ψ l)
    (φ : localTests O) : ψ (transport (velocity (per O φ)) (per O φ)) = 0 := by
  rw [← per_advect _ (velocity_div _)]
  apply vanishes_of_moments hO hc hn hsub h _ (advect_mean _ _)
  · exact (advect_moment _ _ e₁).trans (by rw [component_integral,neg_zero])
  · exact (advect_moment _ _ e₂).trans (by rw [component_integral,neg_zero])

open PhysicalMeanZeroDensity
open AdjointSpatial (spin)

/-- Smooth representative of the projected convection. -/
def convection (Y : SmoothField) : SmoothField := lerayField (spin Y Y)

theorem realize_convection (m : ℕ) (Y : SmoothField) :
    realize m (convection Y) = PhysicalQuadratic.selfConvection m Y (smooth Y) (periodic Y) := by
  rw [convection,realize_lerayField,AdjointSpatial.spin_project_self]

theorem curl_convection (Y : SmoothField) :
    curl (convection Y) = transport Y (curl Y) := by
  have he : spin Y Y = rotate (DistributionSkew.product (curl Y) Y) := by
    apply Subtype.ext
    funext p
    exact (map_smul LinearizedProjectionBounds.quarterTurnCLM
      ((curl Y : Plane → ℝ) p) ((Y : Plane → Plane) p)).symm
  rw [convection,curl_leray,he,transport]

theorem curl_convection_velocity (q : scalars) :
    curl (convection (velocity q)) = transport (velocity q) q := by
  rw [curl_convection]
  apply Subtype.ext
  funext p
  rw [transport_apply _ _ (velocity_div _),transport_apply _ _ (velocity_div _)]
  unfold scalarTransport
  rw [show (curl (velocity q) : Plane → ℝ) = fun x => (q : Plane → ℝ) x - mean q
    from funext (curl_velocity q),fderiv_sub_const]

/-- The local weak vorticity pairing vanishes on genuine convection.
No restriction on the mass is needed since differentiation kills the mean. -/
theorem convection_vanishing (hO : IsOpen O) (hc : IsPreconnected O) (hn : O.Nonempty)
    (hsub : LocalTorusForcing.toTorus '' O ⊆ ω) (h : Local ω ψ l)
    (φ : localTests O) : ψ (curl (convection (velocity (per O φ)))) = 0 := by
  rw [curl_convection_velocity]
  exact vanishing hO hc hn hsub h φ

end ControlFoundations.DistributionNonlinear
