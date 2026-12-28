module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.DistributionRigidity
public import FlowAnalysis.LocalizedPeriodicLift

/-!
# Harmonic-polynomial pressure test and the exterior velocity

Test the pressure equation against the harmonic polynomial x₁² − x₂².
A constant exterior velocity would make the gradient compact after
subtraction of the constant vector. The Poincaré lemma and connectedness
of the exterior produce a compact scalar potential. The harmonic
polynomial test contradicts the nonzero integral of the bump.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory FlowAnalysis RealSmoothSobolev AdjointScalar
open DistributionVortex DistributionAffine2D KillingRigidity DistributionAffine
open LocalMoments DistributionRigidity
open PhysicalStress GlobalVectorCalculus Periodization LocalizedPeriodicLift
open scoped Topology

local notation "P₂" => (ℝ × ℝ)
local notation "T₂" => (univ : Set P₂)
local notation "X₁" => (ContinuousLinearMap.fst ℝ ℝ ℝ)
local notation "X₂" => (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem second_int (b c : P₂ →L[ℝ] ℝ) (q : localTests T₂) :
    Integrable (fun p => b p * c p * (q : SchwartzMap P₂ ℝ) p) :=
  ((b.continuous.mul c.continuous).mul (q : SchwartzMap P₂ ℝ).continuous
    ).integrable_of_hasCompactSupport q.property.1.mul_left

private def second (b c : P₂ →L[ℝ] ℝ) : TestFunctional T₂ where
  toFun q := ∫ p, b p * c p * (q : SchwartzMap P₂ ℝ) p
  map_add' q r := by
    simp only [Submodule.coe_add,add_apply,mul_add]
    exact integral_add (second_int b c q) (second_int b c r)
  map_smul' t q := by
    simp only [Submodule.coe_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ t]
    exact integral_const_mul _ _

private theorem second_derivative (b c : P₂ →L[ℝ] ℝ) (v : P₂) (q : localTests T₂) :
    second b c (testDerivative T₂ v q) =
      -(b v * coordinateFunctional T₂ c q + c v * coordinateFunctional T₂ b q) := by
  let g : P₂ → ℝ := fun p => b p * c p
  have hd (x : P₂) : fderiv ℝ g x v = b v * c x + c v * b x := by
    change fderiv ℝ (⇑b * ⇑c) x v = _
    rw [(b.hasFDerivAt.mul c.hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have ib := (integrable_linear_mul_test c q).const_mul (b v)
  have ic := (integrable_linear_mul_test b q).const_mul (c v)
  have ig : Integrable (fun p => fderiv ℝ g p v * (q : SchwartzMap P₂ ℝ) p) := by
    simp_rw [hd,add_mul,mul_assoc]
    exact ib.add ic
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := g) (g := (q : SchwartzMap P₂ ℝ)) (v := v)
    ig (second_int b c (testDerivative T₂ v q)) (second_int b c q)
    (fun _ _ => b.differentiableAt.mul c.differentiableAt)
    (fun _ _ => (q : SchwartzMap P₂ ℝ).differentiableAt)
  refine h.trans ?_
  simp_rw [hd,add_mul,mul_assoc]
  congr 1
  refine (integral_add ib ic).trans ?_
  rw [integral_const_mul,integral_const_mul]
  rfl

/-- Pairing with the harmonic polynomial H(x) = x₁² - x₂².
Coordinates are measured from the origin of the compact chart. -/
def harmonicPair (q : localTests T₂) : ℝ :=
  ∫ p : P₂, (p.1 ^ 2 - p.2 ^ 2) * (q : SchwartzMap P₂ ℝ) p

private theorem harmonic_pair_eq (q : localTests T₂) :
    harmonicPair q = second X₁ X₁ q - second X₂ X₂ q := by
  unfold harmonicPair
  simp_rw [pow_two,sub_mul]
  exact integral_sub (second_int X₁ X₁ q) (second_int X₂ X₂ q)

/-- The conjugate harmonic polynomial 2x₁x₂ gives this identity by
one integration by parts in each component. -/
private theorem harmonic_div_curl (G : VectorTests T₂) :
    harmonicPair (testDerivative T₂ (1,0) G.1 + testDerivative T₂ (0,1) G.2) =
      -2 * second X₁ X₂ (localCurl G) := by
  rw [harmonic_pair_eq,localCurl,map_add,map_add,map_sub]
  simp only [second_derivative,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',zero_mul,one_mul]
  ring

/-- The mixed pressure term, before normalization of the bump. -/
theorem harmonic_source (φ : localTests T₂) :
    harmonicPair (LocalMoments.pureX φ) = 2 * integralFunctional T₂ φ := by
  have h := LinearMap.congr_fun (distributionDerivative_coordinateFunctional T₂ X₁ (1,0)) φ
  rw [distributionDerivative_apply,LinearMap.smul_apply,smul_eq_mul] at h
  rw [harmonic_pair_eq,LocalMoments.pureX,second_derivative,second_derivative]
  simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    zero_mul,one_mul] at h ⊢
  linarith

/-- The mixed test identity in gradient form. The gradient G is compact and curl-free.
This formulation also permits cutting off the difference from an exterior
constant vector before applying the test. -/
theorem harmonic_pressure_gradient (φ : localTests T₂) (G : VectorTests T₂)
    (hc : localCurl G = 0)
    (hd : testDerivative T₂ (1,0) G.1 + testDerivative T₂ (0,1) G.2 =
      LocalMoments.pureX φ) :
    0 = 2 * integralFunctional T₂ φ := by
  calc
    0 = harmonicPair (testDerivative T₂ (1,0) G.1 + testDerivative T₂ (0,1) G.2) := by
      rw [harmonic_div_curl,hc,map_zero,mul_zero]
    _ = harmonicPair (LocalMoments.pureX φ) := congrArg harmonicPair hd
    _ = 2 * integralFunctional T₂ φ := harmonic_source φ

/-- The mixed test identity for a compact pressure potential ψ satisfying
Δψ = ∂₁²φ in the chart. -/
theorem harmonic_pressure (φ ψ : localTests T₂)
    (hd : LocalMoments.pureX ψ + LocalMoments.pureY ψ = LocalMoments.pureX φ) :
    0 = 2 * integralFunctional T₂ φ := by
  refine harmonic_pressure_gradient φ (testDerivative T₂ (1,0) ψ,
    testDerivative T₂ (0,1) ψ) ?_ hd
  exact sub_eq_zero.mpr (test_derivatives_commute T₂ ψ (1,0) (0,1))

/-- A compact gradient for a unit source would force 0 = 2. -/
theorem no_compact_pressure (φ ψ : localTests T₂) (hm : integralFunctional T₂ φ = 1)
    (hd : LocalMoments.pureX ψ + LocalMoments.pureY ψ = LocalMoments.pureX φ) : False := by
  have h := harmonic_pressure φ ψ hd
  rw [hm,mul_one] at h
  exact (by norm_num : (0:ℝ) ≠ 2) h

namespace CompactPressure
open Filter


local notation "P" => (ℝ × ℝ)
local notation "T" => (univ : Set P)

theorem exterior_connected (r : ℝ) :
    IsPreconnected (Metric.closedBall (0 : P) r)ᶜ := by
  have he : (Metric.closedBall (0 : P) r)ᶜ =
      (Ioi r ×ˢ univ) ∪ (univ ×ˢ Ioi r) ∪ (Iio (-r) ×ˢ univ) ∪ (univ ×ˢ Iio (-r)) := by
    ext x
    simp only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le,
      Prod.norm_def,Real.norm_eq_abs,lt_max_iff,lt_abs,mem_union,mem_prod,
      mem_univ,mem_Ioi,mem_Iio,and_true,true_and,lt_neg]
    tauto
  have hp : r+1 ∈ Ioi r := by simp
  have hn : -r-1 ∈ Iio (-r) := by simp
  rw [he]
  refine IsPreconnected.union (r+1,-r-1) ?_ ?_ ?_ (isPreconnected_univ.prod isPreconnected_Iio)
  · exact .inl (.inl ⟨hp,trivial⟩)
  · exact ⟨trivial,hn⟩
  refine IsPreconnected.union (-r-1,r+1) ?_ ?_ ?_ (isPreconnected_Iio.prod isPreconnected_univ)
  · exact .inr ⟨trivial,hp⟩
  · exact ⟨hn,trivial⟩
  exact IsPreconnected.union (r+1,r+1) ⟨hp,trivial⟩ ⟨trivial,hp⟩
    (isPreconnected_Ioi.prod isPreconnected_univ) (isPreconnected_univ.prod isPreconnected_Ioi)

def form (G : VectorTests T) (x : P) : P →L[ℝ] ℝ :=
  (vectorField G x).1 • X₁ + (vectorField G x).2 • X₂

theorem smooth_form (G : VectorTests T) : ContDiff ℝ (⊤ : ℕ∞) (form G) :=
  ((vectorField_contDiff G).fst.smul contDiff_const).add
    ((vectorField_contDiff G).snd.smul contDiff_const)

theorem symm_form (G : VectorTests T) (hc : localCurl G = 0) (p x y : P) :
    fderiv ℝ (form G) p x y = fderiv ℝ (form G) p y x := by
  let u := fun z => (vectorField G z).1
  let v := fun z => (vectorField G z).2
  have hu : Differentiable ℝ u :=
    (vectorField_contDiff G).fst.differentiable (by simp)
  have hv : Differentiable ℝ v :=
    (vectorField_contDiff G).snd.differentiable (by simp)
  have hd : fderiv ℝ (form G) p =
      (fderiv ℝ u p).smulRight X₁ + (fderiv ℝ v p).smulRight X₂ :=
    (((hu p).hasFDerivAt.smul_const X₁).add ((hv p).hasFDerivAt.smul_const X₂)).fderiv
  have he : fderiv ℝ v p (1,0) - fderiv ℝ u p (0,1) = 0 := by
    exact congrArg (fun q : localTests T => (q : SchwartzMap P ℝ) p) hc
  have expand (L : P →L[ℝ] ℝ) (w : P) :
      L w = w.1 * L (1,0) + w.2 * L (0,1) := by
    conv_lhs => rw [show w = w.1 • ((1,0) : P) + w.2 • ((0,1) : P) by ext <;> simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [hd]
  change (fderiv ℝ u p x * y.1 + fderiv ℝ v p x * y.2) =
    (fderiv ℝ u p y * x.1 + fderiv ℝ v p y * x.2)
  rw [expand _ x,expand (fderiv ℝ v p) x,expand _ y,expand (fderiv ℝ v p) y,
    sub_eq_zero.mp he]
  ring

/-- A closed compactly supported smooth one-form on the plane admits
a compactly supported smooth scalar primitive. -/
theorem potential (G : VectorTests T) (hc : localCurl G = 0) :
    ∃ ψ : localTests T, testDerivative T (1,0) ψ = G.1 ∧
      testDerivative T (0,1) ψ = G.2 := by
  obtain ⟨f,hf⟩ := (convex_univ (𝕜 := ℝ) (E := P)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ ((smooth_form G).differentiable (by simp)).differentiableOn
    (fun x _ => symm_form G hc x)
  have hd (x : P) := hf x (mem_univ _)
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := by
    apply contDiff_infty_iff_fderiv.mpr
    refine ⟨fun x => (hd x).differentiableAt,?_⟩
    rw [show fderiv ℝ f = form G from funext fun x => (hd x).fderiv]
    exact smooth_form G
  obtain ⟨r,hr⟩ := (vectorField_hasCompactSupport G).isCompact.isBounded.subset_closedBall 0
  have hz : EqOn (fderiv ℝ f) 0 (Metric.closedBall (0 : P) r)ᶜ := by
    intro p hp
    have h : vectorField G p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hp (hr hh))
    rw [(hd p).fderiv]
    simp [form,h]
  obtain ⟨c,hc'⟩ := Metric.isClosed_closedBall.isOpen_compl.exists_is_const_of_fderiv_eq_zero
    (𝕜 := ℝ) (exterior_connected r)
    (fun p _ => (hd p).differentiableAt.differentiableWithinAt) hz
  have hk : HasCompactSupport (fun x => f x - c) := by
    apply (isCompact_closedBall (0 : P) r).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (hc' x hn))
  let ψ : localTests T := testOfSmoothCompact (hs.sub contDiff_const) hk (subset_univ _)
  refine ⟨ψ,?_,?_⟩
  · apply Subtype.ext
    ext p
    change fderiv ℝ (fun x => f x - c) p (1,0) = (vectorField G p).1
    rw [((hd p).sub_const c).fderiv]
    simp [form]
  · apply Subtype.ext
    ext p
    change fderiv ℝ (fun x => f x - c) p (0,1) = (vectorField G p).2
    rw [((hd p).sub_const c).fderiv]
    simp [form]

end CompactPressure

private theorem compact_obstruction (U : P₂ → P₂)
    (hs : ContDiff ℝ (⊤ : ℕ∞) U) (hk : HasCompactSupport U)
    (hd : ∀ p, divergence U p = 0) {D : Set P₂} (φ : localTests D)
    (hc : ∀ p, planarCurl U p = (LocalMoments.mixed φ : SchwartzMap P₂ ℝ) p) :
    integralFunctional D φ = 0 := by
  let u := vectorTestOfSmoothCompact hs hk (subset_univ _)
  let ψ : localTests T₂ := ⟨φ.val,φ.property.1,subset_univ _⟩
  have hdiv : testDerivative T₂ (1,0) u.1 + testDerivative T₂ (0,1) u.2 = 0 := by
    apply Subtype.ext
    ext p
    exact hd p
  have hcurl : localCurl u = LocalMoments.mixed ψ := by
    apply Subtype.ext
    ext p
    exact hc p
  -- With curl U = +∂₁∂₂ψ, the actual projected probe is −U.
  -- Consequently G = e₁∂₁ψ + U represents its pressure gradient.
  let G : VectorTests T₂ := (u.1 + testDerivative T₂ (1,0) ψ, u.2)
  have hcG : localCurl G = 0 := by
    change testDerivative T₂ (1,0) u.2 -
      testDerivative T₂ (0,1) (u.1 + testDerivative T₂ (1,0) ψ) = 0
    unfold localCurl LocalMoments.mixed at hcurl
    rw [map_add,← hcurl]
    abel
  have hdG : testDerivative T₂ (1,0) G.1 + testDerivative T₂ (0,1) G.2 =
      LocalMoments.pureX ψ := by
    change testDerivative T₂ (1,0) (u.1 + testDerivative T₂ (1,0) ψ) +
      testDerivative T₂ (0,1) u.2 = _
    rw [map_add,add_right_comm,hdiv,zero_add,LocalMoments.pureX]
  obtain ⟨π,hx,hy⟩ := CompactPressure.potential G hcG
  have hΔ : LocalMoments.pureX π + LocalMoments.pureY π = LocalMoments.pureX ψ := by
    rw [LocalMoments.pureX,LocalMoments.pureY,hx,hy]
    exact hdG
  have h := harmonic_pressure ψ π hΔ
  change integralFunctional T₂ ψ = 0
  linarith

/-- Differentiation does not enlarge the closed support in the chart. -/
theorem support_mixed {D : Set P₂} (φ : localTests D) :
    tsupport (LocalMoments.mixed φ : SchwartzMap P₂ ℝ) ⊆ tsupport (φ : SchwartzMap P₂ ℝ) :=
  (SchwartzMap.tsupport_lineDerivOp_subset (0,1) (testDerivative D (1,0) φ : SchwartzMap P₂ ℝ)
    ).trans (SchwartzMap.tsupport_lineDerivOp_subset (1,0) (φ : SchwartzMap P₂ ℝ))

private theorem shift_derivatives {U Y : P₂ → P₂} {c p : P₂}
    (h : U =ᶠ[𝓝 p] (fun x => Y x - c)) :
    divergence U p = divergence Y p ∧ planarCurl U p = planarCurl Y p := by
  have h₁ : (fun x => (U x).1) =ᶠ[𝓝 p] (fun x => (Y x).1 - c.1) := by
    filter_upwards [h] with x hx
    exact congrArg Prod.fst hx
  have h₂ : (fun x => (U x).2) =ᶠ[𝓝 p] (fun x => (Y x).2 - c.2) := by
    filter_upwards [h] with x hx
    exact congrArg Prod.snd hx
  simp only [divergence,planarCurl,directional,h₁.fderiv_eq,h₂.fderiv_eq,
    fderiv_sub_const,and_self]

/-- A velocity reconstructed from a mixed derivative of a nonzero-mass
test cannot be a constant on the annulus around its support. -/
theorem mixed_velocity_nonconstant {D : Set P₂} {a : ℝ} (_ha : 0 < a) (hs : a < 1/10)
    (φ : localTests D) (hsupp : tsupport (φ : SchwartzMap P₂ ℝ) ⊆ Metric.closedBall 0 a)
    (hφ : 0 < integralFunctional D φ) (c : P₂)
    (hc : ∀ p : P₂, a < ‖p‖ → ‖p‖ < 1/2 →
      (velocity (per D (LocalMoments.mixed φ)) : P₂ → P₂) p = c) : False := by
  let q := LocalMoments.mixed φ
  let f := per D q
  let Y := (velocity f : P₂ → P₂)
  have hq : ∀ p : P₂, (q : SchwartzMap P₂ ℝ) p ≠ 0 → ‖p‖ ≤ a := by
    intro p hp
    have hb := hsupp (support_mixed φ (subset_tsupport _ hp))
    simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  have hf : mean f = 0 := by
    rw [show f = per D (LocalMoments.mixed φ) from rfl,per_mean]
    exact DistributionAffine2D.integral_testDerivative_eq_zero _ _
  have hr : (0:ℝ) < 1/4 := by norm_num
  have hrR : (1:ℝ)/4 < 1/3 := by norm_num
  let U := liftVector hr hrR (fun x => Y x - c)
  have hu : ContDiff ℝ (⊤ : ℕ∞) U := liftVector_contDiff hr hrR
    ((smooth (velocity f)).sub contDiff_const)
  have hk : HasCompactSupport U := liftVector_hasCompactSupport hr hrR _
  have he (p : P₂) (hp : ‖p‖ < 1/2) : U p = Y p - c := by
    by_cases h : ‖p‖ ≤ a
    · have heq : (cutoff hr hrR) p = 1 := by
        apply ContDiffBump.one_of_mem_closedBall
        rw [Metric.mem_closedBall,dist_zero_right]
        change ‖p‖ ≤ 1/4
        linarith
      simp only [U,liftVector,heq,one_smul]
    · have hy : Y p = c := hc p (not_le.mp h) hp
      simp only [U,liftVector,hy,sub_self,smul_zero]
  have hd (p : P₂) : divergence U p = 0 ∧ planarCurl U p = (q : SchwartzMap P₂ ℝ) p := by
    by_cases hp : ‖p‖ < 1/2
    · have heq : U =ᶠ[𝓝 p] (fun x => Y x - c) := by
        filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hp] with x hx
        exact he x hx
      obtain ⟨h₁,h₂⟩ := shift_derivatives heq
      refine ⟨h₁.trans (velocity_div f p),h₂.trans ?_⟩
      change (curl (velocity f) : P₂ → ℝ) p = _
      rw [curl_velocity,hf,sub_zero]
      exact periodize_eq_of_support_margin zero_lt_one hq p (by linarith)
    · have hh : p ∉ tsupport U := by
        intro h
        have hh := liftVector_tsupport_subset_ball hr hrR (fun x => Y x - c) h
        rw [Metric.mem_ball,dist_zero_right] at hh
        linarith
      have hq0 : (q : SchwartzMap P₂ ℝ) p = 0 := by
        by_contra h
        linarith [hq p h]
      rw [hq0]
      exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hh (divergence_tsupport_subset U h)),
        image_eq_zero_of_notMem_tsupport (fun h => hh (planarCurl_tsupport_subset U h))⟩
  exact hφ.ne' (compact_obstruction U hu hk (fun p => (hd p).1) φ (fun p => (hd p).2))

end ControlFoundations.ScalarForcing
