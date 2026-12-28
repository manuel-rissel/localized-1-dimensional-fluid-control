module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropConvection

/-!
# Local vorticity saturation, stresses and the four moments

The curl identity applied to the stress J∇f ⊗ J∇f recovers the curl of
self-interaction. Each trace-free second derivative has all four moments
zero by distributional integration by parts.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.KillingRigidity hiding Plane
open FlowAnalysis.DistributionAffine2D hiding Plane
open scoped Topology ContDiff
variable {Ω Γ D : Set Plane} {E : Submodule ℝ (X Ω)}

namespace Moments

def polynomialFunctional (p : Four) (D : Set Plane) : TestFunctional D :=
  p.constant • integralFunctional D + p.first • xFunctional D + p.second • yFunctional D +
    p.radial • radiusFunctional D

theorem polynomial_integral (p : Four) (φ : localTests D) :
    polynomialFunctional p D φ = ∫ x, p.eval x * (φ : SchwartzMap Plane ℝ) x := by
  let f := (φ : SchwartzMap Plane ℝ)
  have hu : Integrable (fun x => (p.constant + p.first*x.1 + p.second*x.2) * f x) :=
    (Continuous.mul (f := fun x : Plane => p.constant + p.first*x.1 + p.second*x.2)
      (by fun_prop) (φ : SchwartzMap Plane ℝ).continuous).integrable_of_hasCompactSupport
        φ.property.1.mul_left
  have hv : Integrable (fun x => p.radial * (Profile.sq x * f x)) :=
    (((continuous_fst.pow 2).add (continuous_snd.pow 2) |>.mul
      (φ : SchwartzMap Plane ℝ).continuous).integrable_of_hasCompactSupport
        φ.property.1.mul_left).const_mul _
  rw [polynomialFunctional,LinearMap.add_apply,LinearMap.smul_apply,affine_functional_apply]
  change (∫ x, (p.constant+p.first*x.1+p.second*x.2) * f x) +
    p.radial * (∫ x, Profile.sq x * f x) =
      ∫ x, (p.constant + p.first*x.1 + p.second*x.2 + p.radial * Profile.sq x) * f x
  simp_rw [add_mul (p.constant + p.first * _ + p.second * _),mul_assoc p.radial]
  rw [integral_add hu hv,integral_const_mul]

theorem second_polynomial (p : Four) (u v : Plane) :
    distributionDerivative u (distributionDerivative v (polynomialFunctional p D)) =
      p.radial • ((2 * v.1 * u.1 + 2 * v.2 * u.2) • integralFunctional D) := by
  rw [polynomialFunctional,distributionDerivative_add,derivative_affine,
    distributionDerivative_smul,distributionDerivative_add,distributionDerivative_smul,
    distributionDerivative_integralFunctional,smul_zero,zero_add,distributionDerivative_smul,
    radius_second]

theorem test_polynomial_integral (hsub : D ⊆ Ω) (φ : localTests D) (p : Four) :
    (∫ x in Ω, p.eval x * testMap Ω D φ x) = polynomialFunctional p D φ := by
  rw [polynomial_integral]
  have hz (x : Plane) (hx : x ∉ Ω) : p.eval x * (φ : SchwartzMap Plane ℝ) x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (φ : SchwartzMap Plane ℝ) from fun h => hx (hsub (φ.property.2 h))),
      mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply integral_congr_ae
  filter_upwards [testLp_ae Ω φ] with x hx
  exact congrArg (p.eval x * ·) hx

theorem testMap_mem (hsub : D ⊆ Ω) (φ : localTests D) : testMap Ω D φ ∈ patchTests Ω D :=
  ⟨(φ : SchwartzMap Plane ℝ),⟨(φ : SchwartzMap Plane ℝ).smooth _, φ.property.1,
    φ.property.2.trans hsub,(testLp_ae Ω φ).symm⟩,φ.property.2⟩

theorem polynomial_mixed (p : Four) (φ : localTests D) : polynomialFunctional p D (mixed φ) = 0 := by
  have h := LinearMap.congr_fun (second_polynomial (D := D) p (1,0) (0,1)) φ
  simpa [mixed] using h

theorem polynomial_diagonal (p : Four) (φ : localTests D) :
    polynomialFunctional p D (diagonal φ) = 0 := by
  have h := LinearMap.congr_fun (second_polynomial (D := D) p (1,0) (1,0)) φ
  have k := LinearMap.congr_fun (second_polynomial (D := D) p (0,1) (0,1)) φ
  simp at h k
  rw [diagonal,map_sub,h,k,sub_self]

local notation "e₁" => ((1,0) : Plane)
local notation "e₂" => ((0,1) : Plane)

theorem part_second_mul (u v : Plane) {f g : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    part u (part v (f*g)) x =
      (f x * part u (part v g) x + part v g x * part u f x) +
        (g x * part u (part v f) x + part v f x * part u g x) := by
  have h₁ : ContDiff ℝ ∞ (f * part v g) := hf.mul (part_smooth v hg)
  have h₂ : ContDiff ℝ ∞ (g * part v f) := hg.mul (part_smooth v hf)
  rw [part_mul v hf hg,part_add u h₁ h₂,part_mul u hf (part_smooth v hg),
    part_mul u hg (part_smooth v hf)]
  rfl

set_option maxHeartbeats 800000 in
theorem stress_identity {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    part e₂ (part e₁ (part e₁ f * part e₁ f)) x -
    part e₂ (part e₁ (part e₂ f * part e₂ f)) x -
      (part e₁ (part e₁ (part e₁ f * part e₂ f)) x -
       part e₂ (part e₂ (part e₁ f * part e₂ f)) x) = selfCurl f x := by
  have h₁ := part_smooth e₁ hf
  have h₂ := part_smooth e₂ hf
  have comm : part e₁ (part e₂ f) = part e₂ (part e₁ f) := funext (part_comm e₁ e₂ hf)
  rw [part_second_mul _ _ h₁ h₁,part_second_mul _ _ h₂ h₂,part_second_mul _ _ h₁ h₂,
    part_second_mul _ _ h₁ h₂,selfCurl_eq,lap,
    part_add e₂ (part_smooth e₁ h₁) (part_smooth e₂ h₂),
    part_add e₁ (part_smooth e₁ h₁) (part_smooth e₂ h₂)]
  simp only [Pi.add_apply,part_comm e₁ e₂ h₂]
  simp only [comm]
  rw [part_comm e₁ e₂ h₁]
  ring

theorem stress_test {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ D) :
    ∃ z : localTests D, (∀ x, (z : SchwartzMap Plane ℝ) x = selfCurl f x) ∧
      ∀ p, polynomialFunctional p D z = 0 := by
  let S (a b : Plane) : localTests D :=
    testOfSmoothCompact (f := part a f * part b f)
      ((part_smooth a hf).mul (part_smooth b hf)) (hc.fderiv_apply ℝ a).mul_right
      (tsupport_mul_subset_left.trans ((tsupport_fderiv_apply_subset ℝ a).trans hs))
  refine ⟨mixed (S e₁ e₁) - mixed (S e₂ e₂) - diagonal (S e₁ e₂),fun x => stress_identity hf x,?_⟩
  intro p
  rw [map_sub,map_sub,polynomial_mixed,polynomial_mixed,polynomial_diagonal,sub_zero,sub_zero]

end Moments
open Moments

theorem LocalCurls.convections (h : LocalCurls E D) (hsub : D ⊆ Ω) :
    PatchConvections E D := by
  intro f hf hc hs
  obtain ⟨z,hz,hp⟩ := stress_test hf hc hs
  obtain ⟨v,hv,he⟩ := h _ (testMap_mem hsub z) (fun p =>
    (test_polynomial_integral hsub z p).trans (hp p))
  refine ⟨v,hv,?_⟩
  rw [he]
  exact (testLp_ae Ω z).trans (Eventually.of_forall hz)

theorem patchConvections_iff_localCurls (dom : Domain Ω Γ) (hD : IsOpen D)
    (hconn : IsPreconnected D) (hne : D.Nonempty) (hsub : D ⊆ Ω)
    (hc : IsClosed (E : Set (X Ω))) :
    PatchConvections E D ↔ LocalCurls E D :=
  ⟨localCurls_of_convections dom hD hconn hne hsub hc, fun h => h.convections hsub⟩

end Planar.Interior
