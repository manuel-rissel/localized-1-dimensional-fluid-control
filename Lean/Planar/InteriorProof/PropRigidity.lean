module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropLocal
public import FlowAnalysis.DistributionConnected

/-!
# Distributional four-moment rigidity

The mixed derivative and the difference of the diagonal derivatives of
a planar distribution vanish. The common second derivative then has
zero gradient. Subtracting a multiple of the radius squared reduces the
problem to the affine distribution theorem on a connected open set.

The coordinate integrations by parts adapt the Apache-2.0 development
in FlowAnalysis.DistributionAffine2D to the radial polynomial.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
namespace Moments
open Set MeasureTheory LocalizedBoundary.Spatial FlowAnalysis FlowAnalysis.KillingRigidity
open FlowAnalysis.DistributionAffine2D
open scoped ContDiff
variable {D : Set (ℝ × ℝ)}

private theorem integrable_weight {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) (φ : localTests D) :
    Integrable (fun p => f p * (φ : SchwartzMap (ℝ × ℝ) ℝ) p) :=
  (hf.mul (φ : SchwartzMap (ℝ × ℝ) ℝ).continuous).integrable_of_hasCompactSupport
    φ.property.1.mul_left

private theorem sq_cont : Continuous Profile.sq := (continuous_fst.pow 2).add (continuous_snd.pow 2)

def radiusFunctional (D : Set (ℝ × ℝ)) : TestFunctional D where
  toFun φ := ∫ p, Profile.sq p * (φ : SchwartzMap (ℝ × ℝ) ℝ) p
  map_add' φ ψ := by
    simp only [Submodule.coe_add, add_apply, mul_add]
    exact integral_add (integrable_weight sq_cont φ) (integrable_weight sq_cont ψ)
  map_smul' k φ := by
    simp only [Submodule.coe_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ k]
    exact integral_const_mul _ _

private theorem radius_derivative (x v : ℝ × ℝ) :
    fderiv ℝ Profile.sq x v = 2 * v.1 * x.1 + 2 * v.2 * x.2 := by
  have h : HasFDerivAt Profile.sq _ x :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)
  rw [h.fderiv]
  simp
  ring

theorem radius_first (v : ℝ × ℝ) :
    distributionDerivative v (radiusFunctional D) =
      (2 * v.1) • xFunctional D + (2 * v.2) • yFunctional D := by
  apply LinearMap.ext
  intro φ
  let f := (φ : SchwartzMap (ℝ × ℝ) ℝ)
  have ha : Integrable (fun p : ℝ × ℝ => (2*v.1) * (p.1 * f p)) :=
    (integrable_weight continuous_fst φ).const_mul _
  have hb : Integrable (fun p : ℝ × ℝ => (2*v.2) * (p.2 * f p)) :=
    (integrable_weight continuous_snd φ).const_mul _
  have hi : Integrable (fun p => fderiv ℝ Profile.sq p v * f p) := by
    simp_rw [radius_derivative,add_mul,mul_assoc (2*v.1),mul_assoc (2*v.2)]
    exact ha.add hb
  have hp : Differentiable ℝ Profile.sq := by unfold Profile.sq; fun_prop
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := Profile.sq) (g := f) (v := v)
    hi (integrable_weight sq_cont (testDerivative D v φ)) (integrable_weight sq_cont φ)
    (fun x _ => hp x) (fun _ _ => f.differentiableAt)
  change -(∫ p, Profile.sq p * fderiv ℝ f p v) =
    (2 * v.1) * (∫ p, p.1 * f p) + (2 * v.2) * (∫ p, p.2 * f p)
  rw [h,neg_neg]
  simp_rw [radius_derivative,add_mul,mul_assoc (2*v.1),mul_assoc (2*v.2)]
  rw [integral_add ha hb,integral_const_mul,integral_const_mul]

theorem radius_second (u v : ℝ × ℝ) :
    distributionDerivative u (distributionDerivative v (radiusFunctional D)) =
      (2 * v.1 * u.1 + 2 * v.2 * u.2) • integralFunctional D := by
  rw [radius_first,distributionDerivative_add,distributionDerivative_smul,
    distributionDerivative_smul,distributionDerivative_xFunctional,
    distributionDerivative_yFunctional,smul_smul,smul_smul,add_smul]

local notation "δ₁" => distributionDerivative ((1,0) : ℝ × ℝ)
local notation "δ₂" => distributionDerivative ((0,1) : ℝ × ℝ)

theorem four_representation (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty)
    (T : TestFunctional D) (hm : δ₁ (δ₂ T) = 0) (hd : δ₁ (δ₁ T) = δ₂ (δ₂ T)) :
    ∃ p : Four, ∀ φ : localTests D, T φ =
      ∫ x, p.eval x * (φ : SchwartzMap (ℝ × ℝ) ℝ) x := by
  have hm' : δ₂ (δ₁ T) = 0 := (distribution_derivatives_commute T _ _).trans hm
  have h₁ : δ₁ (δ₁ (δ₁ T)) = 0 := by
    rw [hd,distribution_derivatives_commute (δ₂ T),hm,distributionDerivative_zero]
  have h₂ : δ₂ (δ₁ (δ₁ T)) = 0 := by
    rw [distribution_derivatives_commute (δ₁ T),hm',distributionDerivative_zero]
  obtain ⟨k,hk⟩ := (DistributionConnected.gradient_eq_zero_iff_constant ho hc hn _).mp ⟨h₁,h₂⟩
  have hk' : δ₂ (δ₂ T) = k • integralFunctional D := hd.symm.trans hk
  let U := T + (-k / 2) • radiusFunctional D
  have hU (i j : Fin 2) :
      distributionDerivative (coordinateDirection i) (distributionDerivative (coordinateDirection j) U) = 0 := by
    simp only [U,distributionDerivative_add,distributionDerivative_smul,radius_second]
    fin_cases i <;> fin_cases j <;> simp [hm,hm',hk,hk'] <;> module
  obtain ⟨a,b,c,h⟩ := DistributionConnected.affine_integral_representation ho hc hn U hU
  refine ⟨⟨a,b,c,k/2⟩,fun φ => ?_⟩
  let f := (φ : SchwartzMap (ℝ × ℝ) ℝ)
  have hi : Integrable (fun x => (a + b*x.1 + c*x.2) * f x) :=
    integrable_weight (by fun_prop) φ
  have hj : Integrable (fun x => k/2 * (Profile.sq x * f x)) :=
    (integrable_weight sq_cont φ).const_mul _
  have hh : T φ + (-k/2) * (∫ x, Profile.sq x * f x) =
      ∫ x, (a+b*x.1+c*x.2) * f x := h φ
  change T φ = ∫ x, (a + b*x.1 + c*x.2 + k/2 * Profile.sq x) * f x
  simp_rw [add_mul (a + b * _ + c * _),mul_assoc (k/2)]
  rw [integral_add hi hj,integral_const_mul]
  linarith

end Moments
end Planar.Interior
