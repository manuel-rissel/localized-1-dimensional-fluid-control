module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Torque
public import ControlFoundations.DistributionCancelIntegral

/-! # Local dual form of the torque

Rather than differentiating a singular double integral six times, we move
each coordinate of Biot–Savart onto the compact test by skew symmetry.
The resulting smooth function C is quadratic if all mixed torques vanish.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Detection
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open KillingRigidity DistributionAffine2D DistributionAffine AdjointScalar
open DistributionRigidity DistributionNonlinear Disk
open LocalMoments (mixed pureX pureY)
open GreenLogarithm (dot)

abbrev P := ℝ × ℝ
variable {D : Set P}

def coord (b : P →L[ℝ] ℝ) (q : localTests D) : localTests D :=
  testOfSmoothCompact (b.contDiff.mul ((q : SchwartzMap P ℝ).smooth ⊤))
    q.property.1.mul_left (tsupport_mul_subset_right.trans q.property.2)

theorem coord_support (b : P →L[ℝ] ℝ) (q : localTests D) :
    tsupport (coord b q : SchwartzMap P ℝ) ⊆ tsupport (q : SchwartzMap P ℝ) :=
  tsupport_mul_subset_right (f := fun p => b p)

abbrev vel (q : localTests D) : P → P := (velocity (per D q) : P → P)

theorem skew_chart (b : P →L[ℝ] ℝ) (q r : localTests D) :
    (∫ p, b (vel r p) * (q : SchwartzMap P ℝ) p) =
    -(∫ p, b (vel q p) * (r : SchwartzMap P ℝ) p) := by
  have h (f g : localTests D) : (∫ p, b (vel g p) * (f : SchwartzMap P ℝ) p) =
      ∫ p in Periodization.cell 1, (per D f : P → ℝ) p * b (vel g p) := by
    have he := PeriodizationUnfolding.integral_periodic_mul_eq_cell
      (fun p => b (vel g p)) (f : SchwartzMap P ℝ)
      (b.continuous.comp (smooth (velocity (per D g))).continuous)
      (fun p k => congrArg b (periodic (velocity (per D g)) p k))
      (f : SchwartzMap P ℝ).continuous f.property.1 0 0
    rw [he,zero_add]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
  rw [h,h]
  exact DistributionCancel.skew_integral b.toLinearMap _ _

def cross (q : localTests D) (p : P) : ℝ :=
  dot p (vel q p) - (vel (coord e₁ q) p).1 - (vel (coord e₂ q) p).2

theorem cont_vel (q : localTests D) : Continuous (vel q) :=
  (smooth (velocity (per D q))).continuous

theorem cont_cross (q : localTests D) : Continuous (cross q) :=
  (((continuous_fst.mul (cont_vel q).fst).add
    (continuous_snd.mul (cont_vel q).snd)).sub (cont_vel _).fst).sub (cont_vel _).snd

theorem integrable (f : P → ℝ) (hf : Continuous f) (r : localTests D) :
    Integrable (fun p => f p * (r : SchwartzMap P ℝ) p) :=
  (hf.mul (r : SchwartzMap P ℝ).continuous).integrable_of_hasCompactSupport r.property.1.mul_left

theorem torque_cross (q r : localTests D) :
    (∫ p, cross q p * (r : SchwartzMap P ℝ) p) = torque q r + torque r q := by
  have hd : Continuous (fun p => dot p (vel q p)) :=
    (continuous_fst.mul (cont_vel q).fst).add (continuous_snd.mul (cont_vel q).snd)
  have h (b : P →L[ℝ] ℝ) :
      (∫ p, b (vel (coord b q) p) * (r : SchwartzMap P ℝ) p) =
      -coordinateFunctional D b (component (velocity (per D r)) q b) := by
    rw [skew_chart]
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    change b (vel r p) * (b p * (q : SchwartzMap P ℝ) p) =
      b p * (b (vel r p) * (q : SchwartzMap P ℝ) p)
    ring
  have h' : (∫ p, dot p (vel q p) * (r : SchwartzMap P ℝ) p) = torque r q :=
    integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  simp only [cross,sub_mul]
  have h₁ := integrable _ (cont_vel (coord e₁ q)).fst r
  have h₂ := integrable _ (cont_vel (coord e₂ q)).snd r
  have hsub : Integrable (fun p => dot p (vel q p) * (r : SchwartzMap P ℝ) p - (vel (coord e₁ q) p).1 * (r : SchwartzMap P ℝ) p) := (integrable _ hd r).sub h₁
  rw [integral_sub hsub h₂,integral_sub (integrable _ hd r) h₁,
    h',torque_eq_components q r]
  have hx : (∫ p, (vel (coord e₁ q) p).1 * (r : SchwartzMap P ℝ) p) =
      -xFunctional D (component (velocity (per D r)) q e₁) := h e₁
  have hy : (∫ p, (vel (coord e₂ q) p).2 * (r : SchwartzMap P ℝ) p) =
      -yFunctional D (component (velocity (per D r)) q e₂) := h e₂
  rw [hx,hy]
  ring

def density (f : P → ℝ) (hf : Continuous f) (D : Set P) : TestFunctional D where
  toFun r := ∫ p, f p * (r : SchwartzMap P ℝ) p
  map_add' r s := by
    simp only [Submodule.coe_add,add_apply,mul_add]
    exact integral_add (integrable _ hf r) (integrable _ hf s)
  map_smul' a r := by
    simp only [Submodule.coe_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ a]
    exact integral_const_mul _ _

theorem density_inj {f g : P → ℝ} {hf : Continuous f} {hg : Continuous g}
    (ho : IsOpen D) (h : density f hf D = density g hg D) : EqOn f g D := by
  have ht : ContinuousOn (fun p => f p - g p) D := (hf.sub hg).continuousOn
  have hz : ∀ φ : P → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ p, φ p • (f p - g p)) = 0 := by
    intro φ hφ hc hs
    let r := testOfSmoothCompact hφ hc hs
    have he : (∫ p, f p * φ p) = (∫ p, g p * φ p) := LinearMap.congr_fun h r
    simp only [smul_eq_mul, mul_sub, mul_comm (φ _) (f _),mul_comm (φ _) (g _)]
    exact (integral_sub (integrable _ hf r) (integrable _ hg r)).trans (sub_eq_zero.mpr he)
  have hae := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (ht.locallyIntegrableOn ho.measurableSet) hz
  have heq : EqOn (fun p => f p - g p) (fun _ => 0) D :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr hae) ho ht continuousOn_const
  exact fun p hp => sub_eq_zero.mp (heq hp)

theorem second (φ : localTests D) (u v : P) :
    LocalMoments.Balanced (testDerivative D u (testDerivative D v φ)) := by
  have h (b : P →L[ℝ] ℝ) : coordinateFunctional D b (testDerivative D u (testDerivative D v φ)) = 0 := by
    have he := LinearMap.congr_fun (distributionDerivative_coordinateFunctional D b u) (testDerivative D v φ)
    simpa only [distributionDerivative_apply,LinearMap.smul_apply,
      DistributionAffine2D.integral_testDerivative_eq_zero,smul_zero,neg_eq_zero] using he
  exact ⟨DistributionAffine2D.integral_testDerivative_eq_zero _ _,h e₁,h e₂⟩

theorem radial_second (φ : localTests D) (u v : P) :
    moment D (testDerivative D u (testDerivative D v φ)) =
      dot u v * integralFunctional D φ := by
  have h' : distributionDerivative v (distributionDerivative u (moment D)) =
      dot u v • integralFunctional D := by
    rw [moment_derivative,distributionDerivative_add,distributionDerivative_smul,
      distributionDerivative_smul,distributionDerivative_xFunctional,
      distributionDerivative_yFunctional,smul_smul,smul_smul,← add_smul]
    rfl
  simpa only [distributionDerivative_apply,neg_neg,LinearMap.smul_apply,smul_eq_mul] using
    LinearMap.congr_fun h' φ

theorem mixed_four (φ : localTests D) : D4 (mixed φ) := by
  refine ⟨second φ _ _,?_⟩
  simp [mixed,radial_second,dot]

theorem diff_four (φ : localTests D) : D4 (pureY φ - pureX φ) := by
  obtain ⟨hy,hyx,hyy⟩ := second φ (0,1) (0,1)
  obtain ⟨hx,hxx,hxy⟩ := second φ (1,0) (1,0)
  simp only [D4,LocalMoments.Balanced,pureY,pureX,map_sub,hx,hy,hxx,hxy,hyx,hyy,radial_second,
    dot,one_mul,zero_mul,zero_add,add_zero,sub_self,and_self]

def polynomial (α β γ k : ℝ) (p : P) := α + β * p.1 + γ * p.2 + k * radial p

theorem cross_eq {a : ℝ} (ha : 0 < a) (q : localTests (region a))
    (hz : ∀ r : localTests (region a), D4 r → torque q r + torque r q = 0) :
    ∃ α β γ k : ℝ, EqOn (cross q) (polynomial α β γ k) (region a) := by
  let O := region a
  have h (r : localTests O) (hr : D4 r) : density (cross q) (cont_cross q) O r = 0 :=
    (torque_cross q r).trans (hz r hr)
  obtain ⟨α,β,γ,k,he⟩ := DistributionRigidity.quadratic (isOpen_region a)
    (isPreconnected_region ha) ⟨_,zero_mem ha⟩ _
    (fun r => h _ (mixed_four r)) (fun r => h _ (diff_four r))
  have hc : Continuous (fun p : P => α + β * p.1 + γ * p.2) := by fun_prop
  refine ⟨α,β,γ,k,density_inj (hf := cont_cross q)
    (hg := hc.add (continuous_const.mul radial_cont)) (isOpen_region a) ?_⟩
  rw [he]
  apply LinearMap.ext
  intro r
  rw [LinearMap.add_apply,affine_functional_apply,LinearMap.smul_apply,smul_eq_mul]
  change _ + k * (∫ p, radial p * (r : SchwartzMap P ℝ) p) =
    ∫ p, polynomial α β γ k p * (r : SchwartzMap P ℝ) p
  simp only [polynomial,add_mul (α + β * _ + _) (k * _),mul_assoc k]
  rw [integral_add (integrable _ hc r) ((integrable_radial r).const_mul _), integral_const_mul]

end ControlFoundations.ScalarForcing.Detection
