module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedHighCauchy

/-!
# Order-one stability with a square-integrable drive

The H¹ difference equation needs an L²
estimate of the transport difference. In the first term use H¹ × H¹
after the derivative, and in the second put the advecting field in H².
The resulting Gronwall coefficient uses the *integral* of the two H²
norms squared. These estimates give strong H¹ convergence on every
delayed closed interval, including its terminal time.

The differentiated Stokes pairing, comparison argument and averaging
step adapt ControlFoundations.ForcedHighCauchy and ControlFoundations.ForcedRegularity
(Apache-2.0) with the order-one variable coefficient.
-/

@[expose] public section
noncomputable section
namespace Planar.Periodic.OrderOne

open FlowAnalysis Set MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open TorusSmooth SmoothSobolev SobolevLens PhysicalStress CoreTransportSobolev
open SobolevScale SobolevProduct SobolevProductSplits SobolevProductEstimates
open PhysicalHighEnergy SharpNonlinearEnergy PhysicalForcedReference
open PhysicalTranslatedControl (transportField)
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes convection)
open PeriodicSobolev PhysicalHighBootstrap HigherEnergyEvolution
open BoundedDerivative HigherEnergySobolevBridge StokesDerivativeEnergy
open FourierSobolevEnergy SobolevDerivativeBounds DerivativeEnergyCancellation
open PhysicalEnergy DerivativeEnergyNorm
open ControlFoundations
open ControlFoundations.ForcedHighCauchy (interaction residual_equation energyDiff forceDiff)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1800000

abbrev Plane := ℝ × ℝ

def productBound : ℝ := 2 * (SobolevH1Product.productConstant * derivativeFactor 2 +
    embeddingConstant * derivativeFactor 1)

theorem productBound_nonneg : 0 ≤ productBound :=
  mul_nonneg zero_le_two (add_nonneg
    (mul_nonneg SobolevH1Product.productConstant_nonneg (derivativeFactor_nonneg _))
    (mul_nonneg embeddingConstant_nonneg (derivativeFactor_nonneg _)))

private theorem quotient_bound (u v : SmoothVector) :
    ‖vectorL2 (quotientTransport u v)‖ ≤ productBound * ‖ofSmoothVector 1 u‖ * ‖ofSmoothVector 2 v‖ ∧
    ‖vectorL2 (quotientTransport u v)‖ ≤ productBound * ‖ofSmoothVector 2 u‖ * ‖ofSmoothVector 1 v‖ := by
  have hP := SobolevH1Product.productConstant_nonneg
  have hE := embeddingConstant_nonneg
  have h₁ (j : Fin 2) :
      ‖vectorL2 (componentProduct u (vectorDerivativeWord v [j]) j)‖ ≤
      SobolevH1Product.productConstant * ‖ofSmoothVector 1 u‖ *
        (derivativeFactor 2 * ‖ofSmoothVector 2 v‖) :=
    (SobolevH1Product.componentProduct_L2_norm_le u _ j).trans
      (mul_le_mul_of_nonneg_left (norm_word_le_order 2 1 v [j] (by simp))
        (mul_nonneg hP (norm_nonneg _)))
  have h₂ (j : Fin 2) :
      ‖vectorL2 (componentProduct u (vectorDerivativeWord v [j]) j)‖ ≤
      embeddingConstant * ‖ofSmoothVector 2 u‖ * (derivativeFactor 1 * ‖ofSmoothVector 1 v‖) :=
    (SobolevProduct.componentProduct_L2_norm_le u _ j).trans
      (mul_le_mul_of_nonneg_left (norm_word_L2_le_order 1 v [j] (by simp))
        (mul_nonneg hE (norm_nonneg _)))
  rw [quotientTransport, vectorL2_add]
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add (h₁ 0) (h₁ 1)).trans ?_)
    unfold productBound
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hE (derivativeFactor_nonneg 1))
      (norm_nonneg (ofSmoothVector 1 u))) (norm_nonneg (ofSmoothVector 2 v))]
  · refine (norm_add_le _ _).trans ((add_le_add (h₂ 0) (h₂ 1)).trans ?_)
    unfold productBound
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hP (derivativeFactor_nonneg 2))
      (norm_nonneg (ofSmoothVector 2 u))) (norm_nonneg (ofSmoothVector 1 v))]

theorem transport_bound (u v : SmoothField) :
    ‖realize 0 (transportField u v)‖ ≤ productBound * ‖realize 1 u‖ * ‖realize 2 v‖ ∧
    ‖realize 0 (transportField u v)‖ ≤ productBound * ‖realize 2 u‖ * ‖realize 1 v‖ := by
  have he : ‖realize 0 (transportField u v)‖ = ‖vectorL2 (quotientTransport
      (ofPeriodicPlanar u (smooth u) (periodic u)) (ofPeriodicPlanar v (smooth v) (periodic v)))‖ := by
    change ‖ofSmoothVector 0 (ofPeriodicPlanar (transport u v)
      (transport_contDiff (smooth u) (smooth v)) (transport_periodic (periodic u) (periodic v)))‖ = _
    rw [ofPeriodicPlanar_transport u v (smooth _) (smooth _) (periodic _) (periodic _),
      norm_ofSmoothVector_zero]
  rw [he]
  exact quotient_bound _ _

theorem interaction_bound (u v : SmoothField) :
    ‖realize 0 (interaction u v)‖ ≤
      productBound * (‖realize 2 u‖ + ‖realize 2 v‖) * ‖realize 1 (u-v)‖ := by
  rw [interaction,map_add]
  refine (norm_add_le _ _).trans ((add_le_add (transport_bound (u-v) u).1
    (transport_bound v (u-v)).2).trans (le_of_eq ?_))
  ring

private theorem residual_bound (u v f g : SmoothField) :
    ‖realize 0 (ForcedHighCauchy.residual u v f g)‖ ^ 2 ≤
      2 * ‖realize 0 f - realize 0 g‖ ^ 2 +
      4 * productBound ^ 2 * (‖realize 2 u‖ ^ 2 + ‖realize 2 v‖ ^ 2) *
        energyNorm 1 (realize 1 (u-v)) ^ 2 := by
  have hC := productBound_nonneg
  let E := energyNorm 1 (realize 1 (u-v))
  have hB : ‖realize 0 (interaction u v)‖ ≤ productBound * (‖realize 2 u‖ + ‖realize 2 v‖) * E :=
    (interaction_bound u v).trans (mul_le_mul_of_nonneg_left
      (norm_realize_le_energyNorm 1 _) (mul_nonneg hC (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  rw [ForcedHighCauchy.residual,map_sub,map_sub]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
    (le_refl ‖realize 0 f - realize 0 g‖) hB)) 2
  change _ ≤ _ + _ * E ^ 2
  linarith only [h, sq_nonneg (‖realize 0 f - realize 0 g‖ -
    productBound * (‖realize 2 u‖ + ‖realize 2 v‖) * E),
    sq_nonneg (productBound * (‖realize 2 u‖ - ‖realize 2 v‖) * E)]

private theorem stokes_pairing (m : ℕ) (ν : ℝ) (w F : SmoothField)
    (hw : ∀ p, divergence (w : Plane → Plane) p = 0) :
    (∑ a : MultiIndex m, (inner ℂ
      (multiDerivative m a (projection (m : ℝ) (realize m F) - ν • stokes m w))
      (derivativeField m (ofPeriodicPlanar w (smooth _) (periodic _)) a)).re) =
    forcePairing m w F - ν * dissipation m w := by
  let W := ofPeriodicPlanar w (smooth _) (periodic _)
  have hD : (∑ a : MultiIndex m,
      (inner ℂ (differentiatedViscous m w (smooth _) (periodic _) a)
        (derivativeField m W a)).re) = dissipation m w := by
    unfold differentiatedViscous
    rw [ViscousProfiles.ofPeriodicPlanar_negativeLaplacian]
    exact derivativeViscousPairing_eq_dissipation m _
  rw [← hD, forcePairing, derivativePairing, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have he : multiDerivative m a (projection (m : ℝ) (realize m F) - ν • stokes m w) =
      leray (derivativeField m (ofPeriodicPlanar F (smooth _) (periodic _)) a) -
        ν • differentiatedViscous m w (smooth _) (periodic _) a := by
    change (multiDerivative m a).restrictScalars ℝ (projection (m : ℝ) (realize m F) -
      ν • ViscousProfiles.viscousSobolev m w (smooth _) (periodic _)) = _
    simp only [map_sub, map_smul, ContinuousLinearMap.coe_restrictScalars']
    rw [multiDerivative_projection, realize_apply, multiDerivative_planarSobolev,
      multiDerivative_viscousSobolev]
  rw [he, inner_sub_left, Complex.sub_re, inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul]
  congr 1
  exact congrArg Complex.re (projected_word_pairing _ _
    (TorusSolenoidal.ofPeriodicPlanar_hasZeroDivergence w (smooth _) (periodic _) hw)
    (coordinateIndices m a))

variable {ν T a b M : ℝ}

def factor (ν : ℝ) := 4 * ForcedStability.forceCost 1 ν * productBound ^ 2

theorem factor_nonneg (hν : 0 < ν) : 0 ≤ factor ν :=
  mul_nonneg (mul_nonneg (by norm_num) (ForcedStability.forceCost_nonneg _ hν)) (sq_nonneg _)

def rate (u v : Reference ν T) (s : ℝ) : ℝ :=
  ν + factor ν * (‖realize 2 (u.state s)‖ ^ 2 + ‖realize 2 (v.state s)‖ ^ 2)

theorem derivative_bound (hν : 0 < ν) (u v : Reference ν T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ r : ℝ, HasDerivAt (energyDiff 1 u v) r t ∧
      r ≤ rate u v t * energyDiff 1 u v t + 2 * ForcedStability.forceCost 1 ν * forceDiff 1 u v t := by
  let w := fun s => u.state s - v.state s
  let F := ForcedHighCauchy.residual (u.state t) (v.state t) (field u.force t) (field v.force t)
  let d := rhs 1 ν (u.state t) (field u.force t) - rhs 1 ν (v.state t) (field v.force t)
  have hd : HasDerivAt (fun s => realize 1 (w s)) d t := by
    simpa only [w,map_sub, Pi.sub_def] using (u.hasDerivAt 1 t ht).sub (v.hasDerivAt 1 t ht)
  have hw : ∀ p, divergence (w t : Plane → Plane) p = 0 := by
    intro p
    rw [show w t = u.state t - v.state t from rfl, ShiftedRemainderFromFree.divergence_sub,
      u.divergence t ht, v.divergence t ht, sub_zero]
  have h := energyEnvelope_hasDerivAt 1 (fun s => (w s : Plane → Plane))
    (fun _ => smooth _) (fun _ => periodic _)
    (fun a => multiDerivative 1 a d) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev 1 a
      (fun s => (w s : Plane → Plane)) (fun _ => smooth _)
      (fun _ => periodic _) hd)
  refine ⟨2 * energyScale 1 * ∑ a : MultiIndex 1, (inner ℂ (multiDerivative 1 a d)
      (derivativeField 1 (ofPeriodicPlanar (w t) (smooth _) (periodic _)) a)).re,?_,?_⟩
  · unfold energyDiff
    simpa only [energyNorm_realize_sq,w] using h
  have he : d = projection ((1 : ℕ) : ℝ) (realize 1 F) - ν • stokes 1 (w t) :=
    residual_equation 1 ν _ _ _ _
  rw [he, stokes_pairing 1 ν (w t) F hw]
  have h₁ : 2 * energyScale 1 * (forcePairing 1 (w t) F - ν * dissipation 1 (w t)) ≤
      ν * energyDiff 1 u v t + ForcedStability.forceCost 1 ν * ‖realize 0 F‖ ^ 2 := by
    have hE : energyDiff 1 u v t = energyScale 1 * energy 1 (w t) := energyNorm_realize_sq _ _
    rw [hE,ForcedStability.forceCost]
    linarith only [mul_le_mul_of_nonneg_left (ForcedStability.force_absorption 1 hν (w t) F)
      (energyScale_nonneg 1), mul_nonneg (mul_nonneg hν.le (energyScale_nonneg 1))
        (dissipation_nonneg 1 (w t))]
  refine h₁.trans ?_
  have h₂ := mul_le_mul_of_nonneg_left
    (residual_bound (u.state t) (v.state t) (field u.force t) (field v.force t))
    (ForcedStability.forceCost_nonneg 1 hν)
  unfold energyDiff forceDiff rate factor
  dsimp only [F]
  linarith only [h₂]

private theorem integrable_rate (u v : Reference ν T) (ha : a ∈ Icc 0 T) :
    IntegrableOn (rate u v) (Icc a T) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have hc : ContinuousOn (rate u v) (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (((u.state_continuousOn 2).norm.pow 2).add
      ((v.state_continuousOn 2).norm.pow 2)))
  exact (hc.mono hsub).integrableOn_compact isCompact_Icc

private theorem rate_integral_le (hν : 0 < ν) (ha : a ∈ Icc 0 T) (u v : Reference ν T)
    (hu : (∫ s in Icc a T, ‖realize 2 (u.state s)‖ ^ 2) ≤ M)
    (hv : (∫ s in Icc a T, ‖realize 2 (v.state s)‖ ^ 2) ≤ M) :
    (∫ s in a..T, rate u v s) ≤ T * ν + factor ν * (M + M) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have hi : IntervalIntegrable (fun s => ‖realize 2 (u.state s)‖ ^ 2) volume a T :=
    (((u.state_continuousOn 2).norm.pow 2).mono hsub).intervalIntegrable_of_Icc (μ := volume) ha.2
  have hj : IntervalIntegrable (fun s => ‖realize 2 (v.state s)‖ ^ 2) volume a T :=
    (((v.state_continuousOn 2).norm.pow 2).mono hsub).intervalIntegrable_of_Icc (μ := volume) ha.2
  have hk : IntervalIntegrable (fun s => ‖realize 2 (u.state s)‖ ^ 2 +
      ‖realize 2 (v.state s)‖ ^ 2) volume a T := hi.add hj
  unfold rate
  rw [intervalIntegral.integral_add intervalIntegrable_const (hk.const_mul (factor ν)),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi hj, intervalIntegral.integral_of_le ha.2,
    intervalIntegral.integral_of_le ha.2, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ ha.1) hν.le)
    (mul_le_mul_of_nonneg_left (add_le_add hu hv) (factor_nonneg hν))

/-- Stability in H¹ uses only space-time H² bounds for the two paths. -/
theorem reference_estimate (hν : 0 < ν) (ha : a ∈ Icc 0 T) (u v : Reference ν T)
    (hu : (∫ s in Icc a T, ‖realize 2 (u.state s)‖ ^ 2) ≤ M)
    (hv : (∫ s in Icc a T, ‖realize 2 (v.state s)‖ ^ 2) ≤ M)
    {t : ℝ} (ht : t ∈ Icc a T) :
    ‖realize 1 (u.state t) - realize 1 (v.state t)‖ ^ 2 ≤
      Real.exp (T * ν + factor ν * (M + M)) *
        ((comparisonConstant 1 * ‖realize 1 (u.state a) - realize 1 (v.state a)‖)^2 +
          2 * ForcedStability.forceCost 1 ν * ∫ s in Icc 0 T, forceDiff 1 u v s) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have hEc : ContinuousOn (energyDiff 1 u v) (Icc a T) := by
    unfold energyDiff
    simp only [map_sub]
    exact (((energyNorm_continuous 1).comp_continuousOn
      ((u.state_continuousOn 1).sub (v.state_continuousOn 1))).pow 2).mono hsub
  have hFc : Continuous (forceDiff 1 u v) :=
    (((field_contDiff u.force 0).continuous.sub (field_contDiff v.force 0).continuous).norm.pow 2)
  have hd (s : ℝ) (hs : s ∈ Ioo a T) := derivative_bound hν u v (hsub (mem_Icc_of_Ioo hs))
  have hC := mul_nonneg zero_le_two (ForcedStability.forceCost_nonneg 1 hν)
  have h := ForcedEnergyEstimate.dissipative_gronwall (∅ : Finset ℝ)
    (E' := deriv (energyDiff 1 u v)) (A := rate u v) (H := fun _ => 0)
    (F := fun s => 2 * ForcedStability.forceCost 1 ν * forceDiff 1 u v s)
    hEc (sq_nonneg _) (fun s hs _ => (hd s hs).choose_spec.1.differentiableAt.hasDerivAt)
    (integrable_rate u v ha) (continuous_const.integrableOn_Icc)
    (hFc.integrableOn_Icc.const_mul _)
    (fun _ => add_nonneg hν.le (mul_nonneg (factor_nonneg hν) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (fun _ => le_rfl) (fun _ => mul_nonneg hC (sq_nonneg _))
    (fun s hs _ => continuousAt_const.add (continuousAt_const.mul
      (((u.state_continuousAt 2 (hsub (mem_Icc_of_Ioo hs))).norm.pow 2).add
        ((v.state_continuousAt 2 (hsub (mem_Icc_of_Ioo hs))).norm.pow 2))))
    (fun _ _ _ => continuousAt_const) (fun _ _ _ => continuousAt_const.mul hFc.continuousAt)
    (fun s hs _ => by rw [add_zero, (hd s hs).choose_spec.1.deriv]; exact (hd s hs).choose_spec.2)
    ht
  rw [intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (f := forceDiff 1 u v) ha.2, ← integral_Icc_eq_integral_Ioc] at h
  have ht' : ‖realize 1 (u.state t) - realize 1 (v.state t)‖ ^ 2 ≤ energyDiff 1 u v t := by
    rw [← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_realize_le_energyNorm _ _) 2
  have ha' : energyDiff 1 u v a ≤ (comparisonConstant 1 *
      ‖realize 1 (u.state a) - realize 1 (v.state a)‖)^2 := by
    rw [← map_sub]
    exact pow_le_pow_left₀ (energyNorm_nonneg _ _) (energyNorm_le _ _) 2
  have hf' : (∫ s in Icc a T, forceDiff 1 u v s) ≤ ∫ s in Icc 0 T, forceDiff 1 u v s :=
    setIntegral_mono_set hFc.integrableOn_Icc (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  refine (ht'.trans h).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add ha' (mul_le_mul_of_nonneg_left hf' hC))
    (Real.exp_pos _).le).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (rate_integral_le hν ha u v hu hv))
    (add_nonneg (sq_nonneg _) (mul_nonneg hC (integral_nonneg (fun _ => sq_nonneg _))))

/-- A single radius works at every comparison time in the reference interval. -/
theorem stable {ν T M : ℝ} (hν : 0 < ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {a : ℝ}, a ∈ Icc 0 T → ∀ u v : Reference ν T,
      ((∫ s in Icc a T, ‖realize 2 (u.state s)‖ ^ 2) ≤ M) →
      ((∫ s in Icc a T, ‖realize 2 (v.state s)‖ ^ 2) ≤ M) →
      ‖realize 1 (u.state a) - realize 1 (v.state a)‖ < ρ →
      (∫ s in Icc 0 T, forceDiff 1 u v s) < ρ →
      ∀ t ∈ Icc a T, ‖realize 1 (u.state t) - realize 1 (v.state t)‖ < ε := by
  let A := 2 * ForcedStability.forceCost 1 ν
  let B := Real.exp (T * ν + factor ν * (M + M))
  let f := fun r : ℝ => B * ((comparisonConstant 1 * r)^2 + A * r)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < ε^2 := by simpa [f] using sq_pos_of_pos hε
  have hn : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), f r < ε^2 :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds h0))
  obtain ⟨ρ,hρ,hsize⟩ := (eventually_mem_nhdsWithin.and hn).exists
  refine ⟨ρ,hρ,?_⟩
  intro a ha u v hu hv hx hf t ht
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    ((reference_estimate hν ha u v hu hv ht).trans_lt (lt_of_le_of_lt ?_ hsize))
  have hC := comparisonConstant_nonneg 1
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (mul_nonneg hC (norm_nonneg _)) (mul_le_mul_of_nonneg_left hx.le hC) 2)
    (mul_le_mul_of_nonneg_left hf.le
      (mul_nonneg zero_le_two (ForcedStability.forceCost_nonneg 1 hν)))) (Real.exp_pos _).le

/-- Time averaging chooses a comparison point for each pair of solutions.
The initial traces may have no uniform high-order bound. -/
theorem reference_cauchy_after {ν T a b M : ℝ}
    (hν : 0 < ν) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (v : ℕ → Reference ν T) (hM : ∀ n, (∫ s in Icc a T, ‖realize 2 ((v n).state s)‖ ^ 2) ≤ M)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc a b, ‖realize 1 ((v n).state s) - realize 1 ((v k).state s)‖ ^ 2) < ε)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc (0 : ℝ) T, ‖realize 0 (field (v n).force s) -
        realize 0 (field (v k).force s)‖ ^ 2) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ t ∈ Icc b T,
      ‖realize 1 ((v n).state t) - realize 1 ((v k).state t)‖ < ε := by
  intro ε hε
  obtain ⟨ρ,hρ,h⟩ := stable (T := T) (M := M) hν hε
  obtain ⟨N,hN⟩ := hx (ρ^2 * (b-a)) (mul_pos (sq_pos_of_pos hρ) (sub_pos.mpr hab))
  obtain ⟨K,hK⟩ := hf ρ hρ
  refine ⟨max N K,?_⟩
  intro n hn k hk t ht
  have hc : ContinuousOn (fun s => ‖realize 1 ((v n).state s) - realize 1 ((v k).state s)‖ ^ 2)
      (Icc a b) :=
    ((((v n).state_continuousOn 1).sub ((v k).state_continuousOn 1)).norm.pow 2).mono
      (Icc_subset_Icc ha hb)
  obtain ⟨r,hr,he⟩ := AveragedEnergyStart.exists_value_le_average hab hc
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at he
  have hnk := hN n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
  have he' := (sq_lt_sq₀ (norm_nonneg _) hρ.le).mp
    (he.trans_lt ((div_lt_iff₀ (sub_pos.mpr hab)).mpr hnk))
  have hsub : Icc r T ⊆ Icc a T := Icc_subset_Icc_left hr.1
  have htail (i : ℕ) : (∫ s in Icc r T, ‖realize 2 ((v i).state s)‖ ^ 2) ≤ M := by
    have hci := ((v i).state_continuousOn 2).mono (show Icc a T ⊆ Icc 0 T from Icc_subset_Icc_left ha)
    exact (setIntegral_mono_set ((hci.norm.pow 2).integrableOn_compact isCompact_Icc)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)).trans (hM i)
  exact h ⟨ha.trans hr.1,hr.2.trans hb⟩ (v n) (v k)
    (htail n) (htail k) he'
    (hK n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk)) t ⟨hr.2.trans ht.1,ht.2⟩

end Planar.Periodic.OrderOne
