module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedStability
public import ControlFoundations.ForcedEnergyEstimate
public import FlowAnalysis.AveragedEnergyStart
public import FlowAnalysis.PhysicalTranslatedControl
public import FlowAnalysis.PhysicalDriftLipschitz

/-!
# Uniform high-order convergence of smooth forced approximations

The full physical convection has a one-derivative loss down to H².
In each nonleading Leibniz term both factors have at least one derivative
left. This allows the H¹ × H¹ to L² product estimate. Treating the
convection difference as part of a Stokes force then requires only an Hᵐ
bound for the two states and an Hᵐ⁻¹ comparison for the external forces.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedHighCauchy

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

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000

abbrev Plane := ℝ × ℝ

def splitBound (m : ℕ) : ℝ :=
  (embeddingConstant + SobolevH1Product.productConstant) * derivativeFactor m ^ 2

theorem splitBound_nonneg (m : ℕ) : 0 ≤ splitBound m :=
  mul_nonneg (add_nonneg embeddingConstant_nonneg SobolevH1Product.productConstant_nonneg)
    (sq_nonneg _)

theorem split_bound (m : ℕ) (hm : 2 ≤ m)
    (u v : SmoothVector) (j : Fin 2) (js : List (Fin 2)) (hjs : js.length + 1 ≤ m)
    (lr : List (Fin 2) × List (Fin 2)) (hlr : lr ∈ wordSplits js) :
    ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
      (vectorDerivativeWord (vectorDerivativeWord v [j]) lr.2) j)‖ ≤
      splitBound m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by
  have hlen := wordSplits_lengths js lr hlr
  have hC := embeddingConstant_nonneg
  have hD := derivativeFactor_nonneg m
  have hP := SobolevH1Product.productConstant_nonneg
  change ‖vectorL2 (componentProduct (vectorDerivativeWord u lr.1)
    (vectorDerivativeWord v (j :: lr.2)) j)‖ ≤ _
  by_cases hl : lr.1.length = 0
  · have hU := norm_word_le_order m 2 u lr.1 (by omega)
    have hV := norm_word_L2_le_order m v (j :: lr.2) (by simp only [List.length_cons]; omega)
    calc
      _ ≤ embeddingConstant * ‖ofSmoothVector 2 (vectorDerivativeWord u lr.1)‖ *
          ‖vectorL2 (vectorDerivativeWord v (j :: lr.2))‖ :=
        SobolevProduct.componentProduct_L2_norm_le _ _ j
      _ ≤ (embeddingConstant + SobolevH1Product.productConstant) *
          (derivativeFactor m * ‖ofSmoothVector m u‖) *
          (derivativeFactor m * ‖ofSmoothVector m v‖) := by
        gcongr
        exact le_add_of_nonneg_right hP
      _ = _ := by unfold splitBound; ring
  · have hU := norm_word_le_order m 1 u lr.1 (by omega)
    have hV := norm_word_le_order m 1 v (j :: lr.2) (by simp only [List.length_cons]; omega)
    calc
      _ ≤ SobolevH1Product.productConstant *
          ‖ofSmoothVector 1 (vectorDerivativeWord u lr.1)‖ *
          ‖ofSmoothVector 1 (vectorDerivativeWord v (j :: lr.2))‖ :=
        SobolevH1Product.componentProduct_L2_norm_le _ _ j
      _ ≤ (embeddingConstant + SobolevH1Product.productConstant) *
          (derivativeFactor m * ‖ofSmoothVector m u‖) *
          (derivativeFactor m * ‖ofSmoothVector m v‖) := by
        gcongr
        exact le_add_of_nonneg_left hC
      _ = _ := by unfold splitBound; ring

def wordBound (m : ℕ) := 2 * (2 : ℝ)^m * splitBound m

theorem wordBound_nonneg (m : ℕ) : 0 ≤ wordBound m :=
  mul_nonneg (by positivity) (splitBound_nonneg _)

theorem word_bound (m : ℕ) (hm : 2 ≤ m)
    (u v : SmoothVector) (js : List (Fin 2)) (hjs : js.length + 1 ≤ m) :
    ‖vectorL2 (vectorDerivativeWord (quotientTransport u v) js)‖ ≤
      wordBound m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖ := by
  have hcard : ((wordSplits js).length : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [wordSplits_length]
    exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by omega : js.length ≤ m)
  let C := splitBound m * ‖ofSmoothVector m u‖ * ‖ofSmoothVector m v‖
  have hn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (splitBound_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  have hj (j : Fin 2) :
      ‖vectorL2 (vectorDerivativeWord (componentProduct u (vectorDerivativeWord v [j]) j) js)‖ ≤
        (2 : ℝ)^m * C := by
    rw [derivativeWord_componentProduct_expansion]
    exact (norm_list_sum_le_length _ _ _ (fun lr hlr =>
      split_bound m hm u v j js hjs lr hlr)).trans (mul_le_mul_of_nonneg_right hcard hn)
  rw [quotientTransport, vectorDerivativeWord_add, vectorL2_add]
  refine (norm_add_le _ _).trans ((add_le_add (hj 0) (hj 1)).trans (le_of_eq ?_))
  unfold C wordBound
  ring

def convectionBound (m : ℕ) := (3 : ℝ)^m * wordBound m

theorem convectionBound_nonneg (m : ℕ) : 0 ≤ convectionBound m :=
  mul_nonneg (by positivity) (wordBound_nonneg _)

theorem transport_bound (m : ℕ) (hm : 2 ≤ m) (u v : SmoothField) :
    ‖realize (m-1) (transportField u v)‖ ≤
      convectionBound m * ‖realize m u‖ * ‖realize m v‖ := by
  change ‖ofSmoothVector (m-1) (ofPeriodicPlanar (transport u v)
    (transport_contDiff (smooth u) (smooth v)) (transport_periodic (periodic u) (periodic v)))‖ ≤ _
  rw [ofPeriodicPlanar_transport u v (smooth _) (smooth _) (periodic _) (periodic _)]
  let U := ofPeriodicPlanar u (smooth u) (periodic u)
  let V := ofPeriodicPlanar v (smooth v) (periodic v)
  let D := wordBound m * ‖ofSmoothVector m U‖ * ‖ofSmoothVector m V‖
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg (wordBound_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  have hb : ‖vectorL2 (quotientTransport U V)‖ ≤ D := by
    have he : vectorDerivativeWord (quotientTransport U V) [] = quotientTransport U V := by
      ext i q
      rfl
    simpa only [he] using word_bound m hm U V [] (by simp; omega)
  have hj (j : Fin 2) :
      ‖vectorL2 (vectorDerivativeWord (quotientTransport U V) (List.replicate (m - 1) j))‖ ≤ D :=
    word_bound m hm U V _ (by simp only [List.length_replicate]; omega)
  have h := SobolevBackgroundProduct.norm_le_of_three_derivative_bounds (m - 1) (quotientTransport U V) hD hb (hj 0) (hj 1)
  rw [show m - 1 + 1 = m by omega] at h
  refine h.trans (le_of_eq ?_)
  change _ = convectionBound m * ‖ofSmoothVector m U‖ * ‖ofSmoothVector m V‖
  unfold D convectionBound
  ring

def interaction (u v : SmoothField) :=
  transportField (u-v) u + transportField v (u-v)

theorem interaction_projection (m : ℕ) (u v : SmoothField) :
    projection (m : ℝ) (realize m (interaction u v)) = convection m u u - convection m v v := by
  rw [interaction,map_add,map_add,PhysicalDriftLipschitz.convection_diagonal_sub]
  rfl

theorem interaction_bound (m : ℕ) (hm : 2 ≤ m) (u v : SmoothField) :
    ‖realize (m-1) (interaction u v)‖ ≤
      convectionBound m * (‖realize m u‖ + ‖realize m v‖) * ‖realize m (u-v)‖ := by
  rw [interaction,map_add]
  refine (norm_add_le _ _).trans ((add_le_add (transport_bound m hm (u-v) u)
    (transport_bound m hm v (u-v))).trans (le_of_eq ?_))
  ring

theorem convection_bound (m : ℕ) (hm : 2 ≤ m) (u v : SmoothField) :
    ‖convection (m-1) u u - convection (m-1) v v‖ ≤
      convectionBound m * (‖realize m u‖ + ‖realize m v‖) * ‖realize m (u-v)‖ := by
  rw [← interaction_projection]
  exact (projection_norm_le _ _).trans (interaction_bound m hm _ _)

def residual (u v f g : SmoothField) := (f-g) - interaction u v

theorem residual_equation (m : ℕ) (ν : ℝ) (u v f g : SmoothField) :
    rhs m ν u f - rhs m ν v g =
      projection (m : ℝ) (realize m (residual u v f g)) - ν • stokes m (u-v) := by
  change projection (m : ℝ) (realize m f) - ν • stokes m u - convection m u u -
    (projection (m : ℝ) (realize m g) - ν • stokes m v - convection m v v) = _
  rw [residual,map_sub,map_sub,map_sub,map_sub,interaction_projection,map_sub,smul_sub]
  abel

def rate (m : ℕ) (ν M : ℝ) := ν + 2 * ForcedStability.forceCost m ν * (convectionBound m * (M+M))^2

theorem rate_nonneg (m : ℕ) {ν : ℝ} (hν : 0 < ν) (M : ℝ) : 0 ≤ rate m ν M :=
  add_nonneg hν.le (mul_nonneg (mul_nonneg zero_le_two (ForcedStability.forceCost_nonneg m hν)) (sq_nonneg _))

theorem residual_bound (m : ℕ) (hm : 2 ≤ m) {M : ℝ} (u v f g : SmoothField)
    (hu : ‖realize m u‖ ≤ M) (hv : ‖realize m v‖ ≤ M) :
    ‖realize (m-1) (residual u v f g)‖ ^ 2 ≤
      2 * ‖realize (m-1) f - realize (m-1) g‖ ^ 2 +
      2 * (convectionBound m * (M+M))^2 * energyNorm m (realize m (u-v)) ^ 2 := by
  have hM := (norm_nonneg _).trans hu
  have hC := convectionBound_nonneg m
  have hB : ‖realize (m-1) (interaction u v)‖ ≤
      convectionBound m * (M+M) * energyNorm m (realize m (u-v)) := by
    refine (interaction_bound m hm u v).trans ?_
    gcongr
    exact norm_realize_le_energyNorm m _
  rw [residual,map_sub,map_sub]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
    (le_refl ‖realize (m-1) f - realize (m-1) g‖) hB)) 2
  nlinarith only [h,sq_nonneg (‖realize (m-1) f - realize (m-1) g‖ -
    convectionBound m * (M+M) * energyNorm m (realize m (u-v)))]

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

def energyDiff (m : ℕ) (u v : Reference ν T) (t : ℝ) :=
  energyNorm m (realize m (u.state t - v.state t)) ^ 2

def forceDiff (m : ℕ) (u v : Reference ν T) (t : ℝ) :=
  ‖realize (m-1) (field u.force t) - realize (m-1) (field v.force t)‖ ^ 2

theorem derivative_bound (m : ℕ) (hm : 2 ≤ m) (hν : 0 < ν) (u v : Reference ν T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hu : ‖realize m (u.state t)‖ ≤ M)
    (hv : ‖realize m (v.state t)‖ ≤ M) :
    ∃ r : ℝ, HasDerivAt (energyDiff m u v) r t ∧
      r ≤ rate m ν M * energyDiff m u v t + 2 * ForcedStability.forceCost m ν * forceDiff m u v t := by
  let w := fun s => u.state s - v.state s
  let F := residual (u.state t) (v.state t) (field u.force t) (field v.force t)
  let d := rhs m ν (u.state t) (field u.force t) - rhs m ν (v.state t) (field v.force t)
  have hd : HasDerivAt (fun s => realize m (w s)) d t := by
    simpa only [w,map_sub, Pi.sub_def] using (u.hasDerivAt m t ht).sub (v.hasDerivAt m t ht)
  have hw : ∀ p, divergence (w t : Plane → Plane) p = 0 := by
    intro p
    rw [show w t = u.state t - v.state t from rfl, ShiftedRemainderFromFree.divergence_sub,
      u.divergence t ht, v.divergence t ht, sub_zero]
  have h := energyEnvelope_hasDerivAt m (fun s => (w s : Plane → Plane))
    (fun _ => smooth _) (fun _ => periodic _)
    (fun a => multiDerivative m a d) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev m a
      (fun s => (w s : Plane → Plane)) (fun _ => smooth _)
      (fun _ => periodic _) hd)
  refine ⟨2 * energyScale m * ∑ a : MultiIndex m, (inner ℂ (multiDerivative m a d)
      (derivativeField m (ofPeriodicPlanar (w t) (smooth _) (periodic _)) a)).re,?_,?_⟩
  · unfold energyDiff
    simpa only [energyNorm_realize_sq,w] using h
  have he : d = projection (m : ℝ) (realize m F) - ν • stokes m (w t) :=
    residual_equation m ν _ _ _ _
  rw [he, stokes_pairing m ν (w t) F hw]
  have h₁ : 2 * energyScale m * (forcePairing m (w t) F - ν * dissipation m (w t)) ≤
      ν * energyDiff m u v t + ForcedStability.forceCost m ν * ‖realize (m-1) F‖ ^ 2 := by
    have hE : energyDiff m u v t = energyScale m * energy m (w t) := energyNorm_realize_sq _ _
    rw [hE,ForcedStability.forceCost]
    linarith only [mul_le_mul_of_nonneg_left (ForcedStability.force_absorption m hν (w t) F)
      (energyScale_nonneg m), mul_nonneg (mul_nonneg hν.le (energyScale_nonneg m))
        (dissipation_nonneg m (w t))]
  refine h₁.trans ?_
  have h₂ := mul_le_mul_of_nonneg_left
    (residual_bound m hm _ _ (field u.force t) (field v.force t) hu hv)
    (ForcedStability.forceCost_nonneg m hν)
  unfold energyDiff forceDiff rate
  dsimp only [F]
  linarith only [h₂]

theorem reference_estimate (m : ℕ) (hm : 2 ≤ m) (hν : 0 < ν) (ha : a ∈ Icc 0 T)
    (u v : Reference ν T)
    (hu : ∀ t ∈ Icc a T, ‖realize m (u.state t)‖ ≤ M)
    (hv : ∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc a T) :
    ‖realize m (u.state t) - realize m (v.state t)‖ ^ 2 ≤
      Real.exp (T * rate m ν M) *
        ((comparisonConstant m * ‖realize m (u.state a) - realize m (v.state a)‖)^2 +
          2 * ForcedStability.forceCost m ν * ∫ s in Icc 0 T, forceDiff m u v s) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have hEc : ContinuousOn (energyDiff m u v) (Icc a T) := by
    unfold energyDiff
    simp only [map_sub]
    exact (((energyNorm_continuous m).comp_continuousOn
      ((u.state_continuousOn m).sub (v.state_continuousOn m))).pow 2).mono hsub
  have hFc : Continuous (forceDiff m u v) :=
    (((field_contDiff u.force (m-1)).continuous.sub
      (field_contDiff v.force (m-1)).continuous).norm.pow 2)
  have hd (s : ℝ) (hs : s ∈ Ioo a T) := derivative_bound m hm hν u v
    (hsub (mem_Icc_of_Ioo hs)) (hu s (mem_Icc_of_Ioo hs)) (hv s (mem_Icc_of_Ioo hs))
  have hR := rate_nonneg m hν M
  have hC := mul_nonneg zero_le_two (ForcedStability.forceCost_nonneg m hν)
  have h := ForcedEnergyEstimate.dissipative_gronwall (∅ : Finset ℝ)
    (E' := deriv (energyDiff m u v)) (A := fun _ => rate m ν M) (H := fun _ => 0)
    (F := fun s => 2 * ForcedStability.forceCost m ν * forceDiff m u v s)
    hEc (sq_nonneg _) (fun s hs _ => (hd s hs).choose_spec.1.differentiableAt.hasDerivAt)
    (continuous_const.integrableOn_Icc) (continuous_const.integrableOn_Icc)
    (hFc.integrableOn_Icc.const_mul _) (fun _ => hR) (fun _ => le_rfl)
    (fun _ => mul_nonneg hC (sq_nonneg _)) (fun _ _ _ => continuousAt_const)
    (fun _ _ _ => continuousAt_const) (fun _ _ _ => continuousAt_const.mul hFc.continuousAt)
    (fun s hs _ => by rw [add_zero, (hd s hs).choose_spec.1.deriv]; exact (hd s hs).choose_spec.2)
    ht
  rw [intervalIntegral.integral_zero,add_zero,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ha.2,
    ← integral_Icc_eq_integral_Ioc] at h
  have ht' : ‖realize m (u.state t) - realize m (v.state t)‖ ^ 2 ≤ energyDiff m u v t := by
    rw [← map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_realize_le_energyNorm _ _) 2
  have ha' : energyDiff m u v a ≤ (comparisonConstant m *
      ‖realize m (u.state a) - realize m (v.state a)‖)^2 := by
    rw [← map_sub]
    exact pow_le_pow_left₀ (energyNorm_nonneg _ _) (energyNorm_le _ _) 2
  have hf' : (∫ s in Icc a T, forceDiff m u v s) ≤ ∫ s in Icc 0 T, forceDiff m u v s :=
    setIntegral_mono_set hFc.integrableOn_Icc (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hsub)
  refine (ht'.trans h).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add ha' (mul_le_mul_of_nonneg_left hf' hC))
    (Real.exp_pos _).le).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_self _ ha.1) hR))
    (add_nonneg (sq_nonneg _) (mul_nonneg hC (integral_nonneg (fun _ => sq_nonneg _))))

/-- A single radius works at every comparison time in the reference interval. -/
theorem stable (m : ℕ) (hm : 2 ≤ m) {ν T M : ℝ} (hν : 0 < ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {a : ℝ}, a ∈ Icc 0 T → ∀ u v : Reference ν T,
      (∀ t ∈ Icc a T, ‖realize m (u.state t)‖ ≤ M) →
      (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ≤ M) →
      ‖realize m (u.state a) - realize m (v.state a)‖ < ρ →
      (∫ s in Icc 0 T, forceDiff m u v s) < ρ →
      ∀ t ∈ Icc a T, ‖realize m (u.state t) - realize m (v.state t)‖ < ε := by
  let A := 2 * ForcedStability.forceCost m ν
  let B := Real.exp (T * rate m ν M)
  let f := fun r : ℝ => B * ((comparisonConstant m * r)^2 + A * r)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < ε^2 := by simpa [f] using sq_pos_of_pos hε
  have hn : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), f r < ε^2 :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds h0))
  obtain ⟨ρ,hρ,hsize⟩ := (eventually_mem_nhdsWithin.and hn).exists
  refine ⟨ρ,hρ,?_⟩
  intro a ha u v hu hv hx hf t ht
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    ((reference_estimate m hm hν ha u v hu hv ht).trans_lt (lt_of_le_of_lt ?_ hsize))
  have hC := comparisonConstant_nonneg m
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (mul_nonneg hC (norm_nonneg _)) (mul_le_mul_of_nonneg_left hx.le hC) 2)
    (mul_le_mul_of_nonneg_left hf.le
      (mul_nonneg zero_le_two (ForcedStability.forceCost_nonneg m hν)))) (Real.exp_pos _).le

theorem reference_cauchy (m : ℕ) (hm : 2 ≤ m) {ν T a M : ℝ}
    (hν : 0 < ν) (ha : a ∈ Icc 0 T) (v : ℕ → Reference ν T)
    (hb : ∀ n, ∀ t ∈ Icc a T, ‖realize m ((v n).state t)‖ ≤ M)
    (hx : CauchySeq (fun n => realize m ((v n).state a)))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc (0 : ℝ) T, ‖realize (m-1) (field (v n).force s) -
        realize (m-1) (field (v k).force s)‖ ^ 2) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ t ∈ Icc a T,
      ‖realize m ((v n).state t) - realize m ((v k).state t)‖ < ε := by
  intro ε hε
  obtain ⟨ρ,hρ,h⟩ := stable m hm (T := T) (M := M) hν hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx ρ hρ
  obtain ⟨K,hK⟩ := hf ρ hρ
  refine ⟨max N K,?_⟩
  intro n hn k hk
  have hnk := hN n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
  rw [dist_eq_norm] at hnk
  exact h ha _ _ (hb n) (hb k) hnk
    (hK n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk))

/-- Time averaging chooses a comparison point for each pair of solutions.
The initial traces may have no uniform high-order bound. -/
theorem reference_cauchy_after (m : ℕ) (hm : 2 ≤ m) {ν T a b M : ℝ}
    (hν : 0 < ν) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (v : ℕ → Reference ν T) (hM : ∀ n, ∀ t ∈ Icc a T, ‖realize m ((v n).state t)‖ ≤ M)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc a b, ‖realize m ((v n).state s) - realize m ((v k).state s)‖ ^ 2) < ε)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc (0 : ℝ) T, ‖realize (m-1) (field (v n).force s) -
        realize (m-1) (field (v k).force s)‖ ^ 2) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ t ∈ Icc b T,
      ‖realize m ((v n).state t) - realize m ((v k).state t)‖ < ε := by
  intro ε hε
  obtain ⟨ρ,hρ,h⟩ := stable m hm (T := T) (M := M) hν hε
  obtain ⟨N,hN⟩ := hx (ρ^2 * (b-a)) (mul_pos (sq_pos_of_pos hρ) (sub_pos.mpr hab))
  obtain ⟨K,hK⟩ := hf ρ hρ
  refine ⟨max N K,?_⟩
  intro n hn k hk t ht
  have hc : ContinuousOn (fun s => ‖realize m ((v n).state s) - realize m ((v k).state s)‖ ^ 2)
      (Icc a b) :=
    ((((v n).state_continuousOn m).sub ((v k).state_continuousOn m)).norm.pow 2).mono
      (Icc_subset_Icc ha hb)
  obtain ⟨r,hr,he⟩ := AveragedEnergyStart.exists_value_le_average hab hc
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at he
  have hnk := hN n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk)
  have he' := (sq_lt_sq₀ (norm_nonneg _) hρ.le).mp
    (he.trans_lt ((div_lt_iff₀ (sub_pos.mpr hab)).mpr hnk))
  have hsub : Icc r T ⊆ Icc a T := Icc_subset_Icc_left hr.1
  exact h ⟨ha.trans hr.1,hr.2.trans hb⟩ (v n) (v k)
    (fun s hs => hM n s (hsub hs)) (fun s hs => hM k s (hsub hs)) he'
    (hK n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk)) t ⟨hr.2.trans ht.1,ht.2⟩

end ControlFoundations.ForcedHighCauchy
