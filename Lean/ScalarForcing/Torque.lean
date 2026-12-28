module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.TorqueDef
public import ScalarForcing.Lens
public import ScalarForcing.Mixed
public import ControlFoundations.DistributionNonlinear

/-!
# Nonlinear vorticity and the quadratic moment

The chart test for the self-convection of a velocity is
`advect (velocity (per D q)) q`. Its radial moment is minus the
diagonal torque. Polarization produces a chart representative of
the projected mixed interaction with the corresponding bilinear
torque, including the first-moment cancellation.

Consequently it suffices to exhibit one test with zero diagonal
torque whose mixed torque with another test is nonzero. Only the
first field must have available self-convection.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalPhaseSpace PhysicalQuadratic CoreTransportSobolev PhysicalMeanZeroDensity
open KillingRigidity DistributionAffine2D DistributionAffine AdjointScalar
open DistributionRigidity DistributionNonlinear Disk ForcedGeometry
open GreenLogarithm (dot)

attribute [local irreducible] TorusSobolev.HasOrder

variable {D : Set (ℝ × ℝ)} {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {a : ℝ}

theorem torque_eq_components (q r : localTests D) :
    torque q r = xFunctional D (component (velocity (per D r)) q e₁) +
      yFunctional D (component (velocity (per D r)) q e₂) := by
  let Y := velocity (per D r)
  refine Eq.trans ?_ (integral_add
    (integrable_linear_mul_test e₁ (component Y q e₁))
    (integrable_linear_mul_test e₂ (component Y q e₂)))
  apply integral_congr_ae
  filter_upwards with p
  change (q : SchwartzMap (ℝ × ℝ) ℝ) p * dot p ((Y : (ℝ × ℝ) → (ℝ × ℝ)) p) =
    p.1 * (component Y q e₁ : SchwartzMap (ℝ × ℝ) ℝ) p +
    p.2 * (component Y q e₂ : SchwartzMap (ℝ × ℝ) ℝ) p
  simp only [component_apply,dot]
  change _ = p.1 * (((Y : (ℝ × ℝ) → (ℝ × ℝ)) p).1 * _) + p.2 * (((Y : (ℝ × ℝ) → (ℝ × ℝ)) p).2 * _)
  ring

theorem torque_add_left (p q r : localTests D) :
    torque (p+q) r = torque p r + torque q r := by
  have h (b : (ℝ × ℝ) →L[ℝ] ℝ) : component (velocity (per D r)) (p+q) b =
      component (velocity (per D r)) p b + component (velocity (per D r)) q b := by
    apply Subtype.ext
    ext x
    simp only [component_apply,Submodule.coe_add,add_apply,mul_add]
  simp only [torque_eq_components,h]
  simp only [map_add]
  ring

theorem torque_add_right (p q r : localTests D) :
    torque p (q+r) = torque p q + torque p r := by
  have h (b : (ℝ × ℝ) →L[ℝ] ℝ) : component (velocity (per D (q+r))) p b =
      component (velocity (per D q)) p b + component (velocity (per D r)) p b := by
    apply Subtype.ext
    ext x
    simp only [component_apply,Submodule.coe_add,add_apply,Pi.add_apply,map_add,add_mul]
  simp only [torque_eq_components,h]
  simp only [map_add]
  ring

/-- Integration by parts against |x|²/2. The argument holds on any
chart and uses no compact support of the periodic velocity. -/
theorem torque_advect (q r : localTests D) :
    moment D (advect (velocity (per D r)) q) = -torque q r := by
  let Y := velocity (per D r)
  have hx := LinearMap.congr_fun (moment_x (D := D)) (component Y q e₁)
  have hy := LinearMap.congr_fun (moment_y (D := D)) (component Y q e₂)
  rw [distributionDerivative_apply] at hx hy
  rw [advect,map_add,torque_eq_components,← hx,← hy]
  ring

/-- Scalar local chart test for the vorticity of the nonlinear term. -/
def quadraticTest (q : localTests D) : localTests D := advect (velocity (per D q)) q

theorem balanced_quadratic (q : localTests D) : LocalMoments.Balanced (quadraticTest q) := by
  refine ⟨advect_mean _ _,?_,?_⟩
  · exact (advect_moment _ _ e₁).trans (by rw [component_integral,neg_zero])
  · exact (advect_moment _ _ e₂).trans (by rw [component_integral,neg_zero])

theorem realize_quadratic (m : ℕ) (q : localTests D) :
    realize m (velocity (per D (quadraticTest q))) =
      LocalInteraction.quadratic m (velocity (per D q)) := by
  rw [quadraticTest,per_advect _ (velocity_div _),← curl_convection_velocity,convection,
    curl_leray,velocity_curl,correctedField,AdjointSpatial.self_mean _ (velocity_div _),
    map_zero,sub_zero,realize_lerayField,AdjointSpatial.spin_project_self]
  rfl

/-- Polarization is taken in the test space before periodization. -/
def mixedTest (q r : localTests D) : localTests D :=
  quadraticTest (q+r) - quadraticTest q - quadraticTest r

theorem balanced_mixed (q r : localTests D) : LocalMoments.Balanced (mixedTest q r) := by
  have h (f g : localTests D) (hf : LocalMoments.Balanced f) (hg : LocalMoments.Balanced g) :
      LocalMoments.Balanced (f-g) := by
    simp only [LocalMoments.Balanced,map_sub,hf.1,hf.2.1,hf.2.2,hg.1,hg.2.1,hg.2.2,
      sub_self,and_self]
  exact h _ _ (h _ _ (balanced_quadratic _) (balanced_quadratic _)) (balanced_quadratic _)

theorem moment_mixed (q r : localTests D) :
    moment D (mixedTest q r) = -(torque q r + torque r q) := by
  simp only [mixedTest,map_sub,quadraticTest,torque_advect,torque_add_left,torque_add_right]
  ring

theorem realize_mixed (m : ℕ) (q r : localTests D) :
    realize m (velocity (per D (mixedTest q r))) =
      LocalInteraction.interaction m (velocity (per D q)) (velocity (per D r)) := by
  have h (u v : SmoothField) : LocalInteraction.quadratic m (u+v) =
      LocalInteraction.quadratic m u + LocalInteraction.interaction m u v +
      LocalInteraction.quadratic m v :=
    selfConvection_add m u v (smooth _) (smooth _) (periodic _) (periodic _)
  simp only [mixedTest,map_sub,realize_quadratic,map_add,h]
  abel

/-- A zero diagonal torque gives a second available direction for
the linearized evolution. Its partner need not satisfy this condition. -/
theorem witness_of_torque (H : Rules A) (hM : MixedClosure A) (ha : 0 < a)
    (hs : a < 1/10) (hm : LensPairs A ha)
    (ht : ∃ q r : localTests (region a), D4 q ∧ D4 r ∧ torque q q = 0 ∧
      torque q r + torque r q ≠ 0) : MomentWitness A a := by
  obtain ⟨q,r,hq,hr,hqq,hqr⟩ := ht
  have hqv := (four_moments H ha hs hm q hq.1 hq.2).2
  have hrv := (four_moments H ha hs hm r hr.1 hr.2).2
  have hb := (four_moments H ha hs hm _ (balanced_quadratic q)
    (by rw [quadraticTest,torque_advect,hqq,neg_zero])).2
  rw [realize_quadratic] at hb
  refine ⟨mixedTest q r,balanced_mixed _ _,?_,?_⟩
  · rw [moment_mixed]
    exact neg_ne_zero.mpr hqr
  · rw [realize_mixed]
    exact hM _ _ (velocity_div _) (velocity_div _) hb hqv hrv

end ControlFoundations.ScalarForcing
