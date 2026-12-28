module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.LocalMoments
public import ControlFoundations.DistributionAffine

/-!
# The isotropic Hessian in the scalar local vorticity argument

The two independent lens identities force the Hessian to be k times the
identity on a connected open set. A single curl test with nonzero angular
moment fixes k. The quadratic potential below is half the squared distance
in Euclidean coordinates.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.DistributionRigidity

open Set MeasureTheory FlowAnalysis KillingRigidity DistributionAffine2D
open DistributionVortex LocalMoments

abbrev Plane := ℝ × ℝ
variable {D : Set Plane}

def radial (p : Plane) : ℝ := (p.1^2 + p.2^2)/2

theorem radial_cont : Continuous radial := by unfold radial; fun_prop

theorem radial_diff (p : Plane) : DifferentiableAt ℝ radial p := by unfold radial; fun_prop

theorem radial_derivative (p v : Plane) : fderiv ℝ radial p v = v.1 * p.1 + v.2 * p.2 := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h := ((hx.mul hx).add (hy.mul hy)).mul_const ((2 : ℝ)⁻¹)
  unfold radial
  simp only [pow_two,div_eq_mul_inv]
  refine (congrArg (fun F : Plane →L[ℝ] ℝ => F v) h.fderiv).trans ?_
  simp [smul_eq_mul]
  ring

theorem integrable_radial (φ : localTests D) :
    Integrable (fun p => radial p * (φ : SchwartzMap Plane ℝ) p) :=
  (radial_cont.mul (φ : SchwartzMap Plane ℝ).continuous).integrable_of_hasCompactSupport
    φ.property.1.mul_left

def moment (D : Set Plane) : TestFunctional D where
  toFun φ := ∫ p, radial p * (φ : SchwartzMap Plane ℝ) p
  map_add' φ χ := by
    simp only [Submodule.coe_add,add_apply,mul_add]
    exact integral_add (integrable_radial φ) (integrable_radial χ)
  map_smul' a φ := by
    simp only [Submodule.coe_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ a]
    exact integral_const_mul _ _

theorem moment_derivative (v : Plane) :
    distributionDerivative v (moment D) = v.1 • xFunctional D + v.2 • yFunctional D := by
  apply LinearMap.ext
  intro φ
  have ix := (integrable_linear_mul_test (ContinuousLinearMap.fst ℝ ℝ ℝ) φ).const_mul v.1
  have iy := (integrable_linear_mul_test (ContinuousLinearMap.snd ℝ ℝ ℝ) φ).const_mul v.2
  have ig : Integrable (fun p => fderiv ℝ radial p v * (φ : SchwartzMap Plane ℝ) p) := by
    simp_rw [radial_derivative,add_mul,mul_assoc]
    exact ix.add iy
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := radial) (g := (φ : SchwartzMap Plane ℝ)) (v := v)
    ig (integrable_radial (testDerivative D v φ)) (integrable_radial φ)
    (fun p _ => radial_diff p) (fun _ _ => (φ : SchwartzMap Plane ℝ).differentiableAt)
  change -(∫ p, radial p * fderiv ℝ (φ : SchwartzMap Plane ℝ) p v) =
    v.1 * (∫ p, p.1 * (φ : SchwartzMap Plane ℝ) p) +
      v.2 * (∫ p, p.2 * (φ : SchwartzMap Plane ℝ) p)
  rw [h,neg_neg]
  simp_rw [radial_derivative, add_mul, mul_assoc]
  refine (integral_add ix iy).trans ?_
  rw [integral_const_mul,integral_const_mul]
  rfl

theorem moment_x : distributionDerivative (1,0) (moment D) = xFunctional D := by
  simp only [moment_derivative,one_smul,zero_smul,add_zero]

theorem moment_y : distributionDerivative (0,1) (moment D) = yFunctional D := by
  simp only [moment_derivative,one_smul,zero_smul,zero_add]

def localCurl (v : VectorTests D) : localTests D :=
  testDerivative D (1,0) v.2 - testDerivative D (0,1) v.1

theorem on_curl (T : TestFunctional D) (v : VectorTests D) :
    T (localCurl v) = -(distributionDerivative (1,0) T v.2) +
      distributionDerivative (0,1) T v.1 := by
  rw [localCurl,map_sub,distributionDerivative_apply,distributionDerivative_apply,neg_neg,sub_eq_add_neg]

theorem moment_curl (v : VectorTests D) :
    moment D (localCurl v) = -LocalForcing.angularMoment v := by
  rw [on_curl,moment_x,moment_y,LocalForcing.angularMoment]
  ring

theorem balanced_curl (v : VectorTests D)
    (hv₀ : integralFunctional D v.1 = 0) (hv₁ : integralFunctional D v.2 = 0) :
    LocalMoments.Balanced (localCurl v) := by
  unfold LocalMoments.Balanced
  simp only [on_curl,distributionDerivative_integralFunctional,distributionDerivative_xFunctional,
    distributionDerivative_yFunctional,LinearMap.zero_apply,LinearMap.smul_apply,hv₀,hv₁,
    smul_zero,neg_zero,add_zero,and_self]

/-- The constant diagonal of the Hessian follows by commuting mixed
derivatives in the algebraic dual of compact smooth tests. -/
theorem isotropic_hessian (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (T : TestFunctional D) (hm : ∀ h, T (mixed h) = 0)
    (hd : ∀ h, T (pureY h - pureX h) = 0) :
    ∃ k : ℝ, distributionDerivative (1,0) (distributionDerivative (1,0) T) =
        k • integralFunctional D ∧
      distributionDerivative (0,1) (distributionDerivative (0,1) T) = k • integralFunctional D ∧
      distributionDerivative (1,0) (distributionDerivative (0,1) T) = 0 ∧
      distributionDerivative (0,1) (distributionDerivative (1,0) T) = 0 := by
  have hxy : distributionDerivative (1,0) (distributionDerivative (0,1) T) = 0 := by
    ext h
    simpa only [mixed,distributionDerivative_apply,neg_neg,LinearMap.zero_apply] using hm h
  have hyx : distributionDerivative (0,1) (distributionDerivative (1,0) T) = 0 :=
    (distribution_derivatives_commute T _ _).trans hxy
  have he : distributionDerivative (0,1) (distributionDerivative (0,1) T) =
      distributionDerivative (1,0) (distributionDerivative (1,0) T) := by
    ext h
    simpa only [pureX,pureY,distributionDerivative_apply,neg_neg,map_sub,sub_eq_zero] using hd h
  have hx : distributionDerivative (1,0)
      (distributionDerivative (1,0) (distributionDerivative (1,0) T)) = 0 := by
    rw [← he,distribution_derivatives_commute (distributionDerivative (0,1) T),
      hxy,distributionDerivative_zero]
  have hy : distributionDerivative (0,1)
      (distributionDerivative (1,0) (distributionDerivative (1,0) T)) = 0 := by
    rw [distribution_derivatives_commute (distributionDerivative (1,0) T) (0,1) (1,0),
      hyx,distributionDerivative_zero]
  obtain ⟨k,hk⟩ := (DistributionConnected.gradient_eq_zero_iff_constant ho hc hn _).mp ⟨hx,hy⟩
  exact ⟨k,hk,he.trans hk,hxy,hyx⟩

theorem quadratic (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (T : TestFunctional D) (hm : ∀ h, T (mixed h) = 0)
    (hd : ∀ h, T (pureY h - pureX h) = 0) :
    ∃ a b c k : ℝ, T = a • integralFunctional D + b • xFunctional D +
      c • yFunctional D + k • moment D := by
  obtain ⟨k,hxx,hyy,hxy,hyx⟩ := isotropic_hessian ho hc hn T hm hd
  let U := T + (-k) • moment D
  have hz : ∀ i j : Fin 2, distributionDerivative (coordinateDirection i)
      (distributionDerivative (coordinateDirection j) U) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [U,Fin.zero_eta,Fin.isValue,Fin.reduceFinMk,coordinateDirection_zero,
        coordinateDirection_one,distributionDerivative_add,distributionDerivative_smul,
        moment_x,moment_y,distributionDerivative_xFunctional,distributionDerivative_yFunctional,
        one_smul,zero_smul,smul_zero,hxx,hyy,hxy,hyx,add_zero] <;> module
  obtain ⟨a,b,c,he⟩ := (DistributionConnected.hessian_eq_zero_iff_affine ho hc hn U).mp hz
  refine ⟨a,b,c,k,?_⟩
  rw [← he]
  unfold U
  module

theorem affine_of_seed (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (T : TestFunctional D) (hm : ∀ h, T (mixed h) = 0)
    (hd : ∀ h, T (pureY h - pureX h) = 0)
    (W : VectorTests D) (hW₀ : integralFunctional D W.1 = 0)
    (hW₁ : integralFunctional D W.2 = 0) (hWa : LocalForcing.angularMoment W ≠ 0)
    (hW : T (localCurl W) = 0) :
    ∃ a b c : ℝ, T = a • integralFunctional D + b • xFunctional D + c • yFunctional D := by
  obtain ⟨a,b,c,k,he⟩ := quadratic ho hc hn T hm hd
  obtain ⟨h0,h1,h2⟩ := balanced_curl W hW₀ hW₁
  rw [he] at hW
  simp only [LinearMap.add_apply,LinearMap.smul_apply,h0,h1,h2,mul_zero,add_zero,
    zero_add,moment_curl,smul_eq_mul] at hW
  have hk := (mul_eq_zero.mp hW).resolve_right (neg_ne_zero.mpr hWa)
  exact ⟨a,b,c,by simpa only [hk,zero_smul,add_zero] using he⟩

end ControlFoundations.DistributionRigidity
