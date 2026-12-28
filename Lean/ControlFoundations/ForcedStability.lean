module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ReferenceStability
public import ControlFoundations.FirstOrderEnergy

/-!
# Stability for square-integrable forcing one derivative below the state

Moving a single coordinate derivative onto the velocity costs one factor of
viscous dissipation. This yields a time-integrated comparison of smooth
solutions at every positive integer order, uniform over reference families
with a bounded product of duration and high Sobolev norm.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedStability

open FlowAnalysis PhysicalControlReachability PhysicalDifferenceEnergy
open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic
open ViscousProfiles HigherEnergyEvolution HigherEnergyForcing
open BoundedDerivative FourierSobolevEnergy SobolevLens PeriodicSobolev
open SmoothSobolev CoreTransportSobolev MixedLinearity
open DerivativeEnergyNorm PhysicalForcedReference PhysicalControlWords MeasureTheory
open TorusSmooth TorusFourier DerivativeEnergyCancellation PhysicalEnergy
open PhysicalHighBootstrap StokesDerivativeEnergy SobolevDerivativeBounds
open HigherEnergySobolevBridge FixedBackgroundEnergy
open ReferenceStability
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- Integration by parts on the quotient for a single derivative. -/
theorem coordinate_skew (f w : SmoothVector) (j : Fin 2) :
    inner ℂ (coordinateL2 f j) (vectorL2 w) =
      - inner ℂ (vectorL2 f) (coordinateL2 w j) := by
  rw [← fourier.inner_map_map, ← fourier.inner_map_map (vectorL2 f),
    lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  apply tsum_congr
  intro k
  rw [coordinateL2_fourier, coordinateL2_fourier, inner_smul_left,
    inner_smul_right, symbol_conj, neg_mul]

private theorem word_cons (f : SmoothVector) (j : Fin 2) (js : List (Fin 2)) :
    vectorL2 (vectorDerivativeWord f (j :: js)) =
      coordinateL2 (vectorDerivativeWord f js) j := by
  apply fourier.injective
  apply lp.ext
  funext k
  rw [vectorWord_fourier, coordinateL2_fourier, vectorWord_fourier,
    List.map_cons, List.prod_cons, mul_smul]

private theorem word_le (m : ℕ) (f : SmoothVector) (js : List (Fin 2))
    (hl : js.length ≤ m - 1) :
    ‖vectorL2 (vectorDerivativeWord f js)‖ ≤
      (2 * Real.pi) ^ m * ‖ofSmoothVector (m-1) f‖ := by
  rw [← wordDerivative_ofSmoothVector (m-1) js hl f]
  refine (wordDerivative_norm_le _ _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega)) (norm_nonneg _)

private theorem young {ν : ℝ} (hν : 0 < ν) {x y z E : ℝ} (h : x ≤ y * z)
    (he : z^2 ≤ E) :
    2*x ≤ ν*E + y^2/ν := by
  apply (mul_le_mul_iff_right₀ hν).mp
  rw [mul_add, mul_div_cancel₀ _ hν.ne']
  nlinarith only [mul_le_mul_of_nonneg_left h hν.le,
    mul_le_mul_of_nonneg_left he (sq_nonneg ν), sq_nonneg (ν*z-y)]

private theorem word_force_le (m : ℕ) {ν : ℝ} (hν : 0 < ν) (f w : SmoothVector)
    (js : List (Fin 2)) (hl : js.length ≤ m) :
    2 * (inner ℂ (vectorL2 (vectorDerivativeWord f js))
      (vectorL2 (vectorDerivativeWord w js))).re ≤
    ν * (‖vectorL2 (vectorDerivativeWord w js)‖ ^ 2 +
      (‖coordinateL2 (vectorDerivativeWord w js) 0‖ ^ 2 +
       ‖coordinateL2 (vectorDerivativeWord w js) 1‖ ^ 2)) +
    ((2 * Real.pi) ^ m * ‖ofSmoothVector (m - 1) f‖)^2 / ν := by
  cases js with
  | nil =>
    apply young hν (z := ‖vectorL2 (vectorDerivativeWord w [])‖)
    · exact (le_abs_self _).trans ((PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (word_le m f [] (Nat.zero_le _)) (norm_nonneg _)))
    · exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))
  | cons j js =>
    rw [word_cons f, coordinate_skew]
    apply young hν (z := ‖coordinateL2 (vectorDerivativeWord w (j :: js)) j‖)
    · rw [Complex.neg_re]
      exact (neg_le_abs _).trans ((PhysicalEnergyEvolution.abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right
          (word_le m f js (by simp only [List.length_cons] at hl; omega)) (norm_nonneg _)))
    · refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
      fin_cases j
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)

/-- The full force contribution uses H^(m−1) only. At the empty word
the energy itself pays for the missing constant Fourier mode. -/
theorem force_absorption (m : ℕ) {ν : ℝ} (hν : 0 < ν) (w f : SmoothField) :
    2 * forcePairing m w f ≤
      ν * (energy m w + dissipation m w) +
        (derivativeEnergyConstant m / ν) * ‖realize (m-1) f‖ ^ 2 := by
  let F := ofPeriodicPlanar f (smooth f) (periodic f)
  let W := ofPeriodicPlanar w (smooth w) (periodic w)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    word_force_le m hν F W (coordinateIndices m a) (BoundedDerivative.coordinateIndices_length_le m a))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  refine h.trans (le_of_eq (congrArg (fun r => ν * (energy m w + dissipation m w) + r) ?_))
  change _ * (((2 * Real.pi) ^ m * ‖realize (m-1) f‖)^2 / ν) = _
  rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, derivativeEnergyConstant]
  ring

/-- A coefficient valid under the unit bootstrap bound in H^m. -/
def selfRate (m : ℕ) (ν : ℝ) : ℝ :=
  if m = 2 then ν + h2Coefficient ν else 2 * highCoefficient m

theorem selfRate_nonneg (m : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 ≤ selfRate m ν := by
  unfold selfRate
  split
  · exact add_nonneg hν.le (h2Coefficient_nonneg hν)
  · exact mul_nonneg zero_le_two (highCoefficient_nonneg m)

theorem self_absorption (m : ℕ) (hm : 1 ≤ m) {ν : ℝ} (hν : 0 < ν)
    (w : SmoothField) (hw : ∀ p, divergence (w : Plane → Plane) p = 0)
    (hb : ‖realize m w‖ ≤ 1) :
    2 * |nonlinearPairing m w| ≤
      ν * dissipation m w + selfRate m ν * energy m w := by
  by_cases h : m = 1
  · subst m
    rw [nonlinearPairing_one w hw, abs_zero, mul_zero]
    exact add_nonneg (mul_nonneg hν.le (dissipation_nonneg _ _))
      (mul_nonneg (selfRate_nonneg _ hν) (energy_nonneg _ _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [one_pow] at hsq
  unfold selfRate
  split
  next he =>
    subst m
    refine (h2_nonlinear_absorption hν w hw).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_of_le_one_right (h2Coefficient_nonneg hν) hsq)) (energy_nonneg _ _))
  next he =>
    refine (high_nonlinear_bound m (by omega) w hw).trans ?_
    apply le_add_of_nonneg_of_le (mul_nonneg hν.le (dissipation_nonneg _ _))
    apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (highCoefficient_nonneg _)

private theorem balance (m : ℕ) (ν : ℝ) (U w f : SmoothField)
    (hw : ∀ p, divergence (w : Plane → Plane) p = 0)
    (d : Sobolev (m : ℝ)) (heq : d + mixed m U w + ν • viscosity m w + convection m w =
      projection (m : ℝ) (realize m f)) :
    (∑ a : MultiIndex m, (inner ℂ (multiDerivative m a d)
      (derivativeField m (ofPeriodicPlanar w (smooth _) (periodic _)) a)).re) +
      backgroundDerivativePairing m U w (smooth _) (smooth _) (periodic _) (periodic _) +
      ν * dissipation m w + nonlinearPairing m w = forcePairing m w f := by
  have h := finite_pairing_balance
    (derivativeField m (ofPeriodicPlanar w (smooth _) (periodic _)))
    (fun a => multiDerivative m a d)
    (differentiatedMixed m U w (smooth _) (smooth _) (periodic _) (periodic _))
    (differentiatedViscous m w (smooth _) (periodic _))
    (differentiatedSelf m w (smooth _) (periodic _))
    (fun a => multiDerivative m a (projection (m : ℝ) (realize m f))) 1 ν
    (differentiated_forced_equation m U w (smooth _) (smooth _) (periodic _) (periodic _)
      d (projection (m : ℝ) (realize m f)) 1 ν (by simpa only [one_smul, mixed, viscosity, convection] using heq))
  have hD : (∑ a : MultiIndex m,
      (inner ℂ (differentiatedViscous m w (smooth _) (periodic _) a)
        (derivativeField m (ofPeriodicPlanar w (smooth _) (periodic _)) a)).re) =
      dissipation m w := by
    unfold differentiatedViscous
    rw [ofPeriodicPlanar_negativeLaplacian]
    exact derivativeViscousPairing_eq_dissipation m _
  rw [hD, one_mul, one_mul] at h
  refine h.trans ?_
  unfold forcePairing derivativePairing
  apply Finset.sum_congr rfl
  intro a _
  rw [multiDerivative_projection, realize_apply, multiDerivative_planarSobolev]
  exact congrArg Complex.re (projected_word_pairing _ _
    (TorusSolenoidal.ofPeriodicPlanar_hasZeroDivergence w (smooth _) (periodic _) hw)
    (coordinateIndices m a))

def rate (m : ℕ) (ν M : ℝ) : ℝ :=
  2 * backgroundCoefficient m M + (selfRate m ν + ν)

theorem rate_nonneg (m : ℕ) {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) : 0 ≤ rate m ν M :=
  add_nonneg (mul_nonneg zero_le_two (backgroundCoefficient_nonneg m hM))
    (add_nonneg (selfRate_nonneg m hν) hν.le)

def forceCost (m : ℕ) (ν : ℝ) : ℝ :=
  energyScale m * (derivativeEnergyConstant m / ν)

theorem forceCost_nonneg (m : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 ≤ forceCost m ν :=
  mul_nonneg (energyScale_nonneg m) (div_nonneg (derivativeEnergyConstant_nonneg m) hν.le)

set_option maxHeartbeats 600000 in
private theorem pairing_bound (m : ℕ) (hm : 1 ≤ m) {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (U w f : SmoothField) (hU : ∀ p, divergence (U : Plane → Plane) p = 0)
    (hw : ∀ p, divergence (w : Plane → Plane) p = 0)
    (hbg : ‖realize (m+3) U‖ ≤ M) (hb : ‖realize m w‖ ≤ 1)
    (d : Sobolev (m : ℝ)) (heq : d + mixed m U w + ν • viscosity m w + convection m w =
      projection (m : ℝ) (realize m f)) :
    2 * energyScale m * (∑ a : MultiIndex m, (inner ℂ (multiDerivative m a d)
      (derivativeField m (ofPeriodicPlanar w (smooth _) (periodic _)) a)).re) ≤
      rate m ν M * energyNorm m (realize m w) ^ 2 +
      forceCost m ν * ‖realize (m-1) f‖ ^ 2 := by
  let b := backgroundDerivativePairing m U w (smooth _) (smooth _) (periodic _) (periodic _)
  have hQ := fixed_background_derivative_energy_bound m U w (smooth _) (smooth _)
    (periodic _) (periodic _) hU hw
  have hq : -b ≤ (Fintype.card (MultiIndex m) : ℝ) * backgroundEnergyConstant m *
      M * ‖realize m w‖ ^ 2 := by
    refine ((neg_le_abs b).trans hQ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbg
      (mul_nonneg (Nat.cast_nonneg _) (backgroundEnergyConstant_nonneg _))) (sq_nonneg _)
  have he := balance m ν U w f hw d heq
  have hF := force_absorption m hν w f
  have hN := self_absorption m hm hν w hw hb
  have hB : -(energyScale m) * b ≤
      backgroundCoefficient m M * energyNorm m (realize m w) ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hq (energyScale_nonneg m)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_realize_le_energyNorm m w) 2) (backgroundCoefficient_nonneg m hM)
    refine le_trans ?_ h₂
    unfold backgroundCoefficient
    linarith only [h₁]
  have hE : energyNorm m (realize m w) ^ 2 = energyScale m * energy m w :=
    energyNorm_realize_sq m w
  rw [hE] at hB ⊢
  change _ + b + _ + _ = _ at he
  unfold rate forceCost
  linarith only [congrArg (fun x : ℝ => energyScale m * x) he, hB,
    mul_le_mul_of_nonneg_left hF (energyScale_nonneg m),
    mul_le_mul_of_nonneg_left hN (energyScale_nonneg m),
    mul_le_mul_of_nonneg_left (neg_le_abs (nonlinearPairing m w)) (energyScale_nonneg m)]

theorem derivative_bound (m : ℕ) (hm : 1 ≤ m) {ν : ℝ} (hν : 0 < ν)
    (u v f g : ℝ → SmoothField) {t M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hue : HasDerivAt (fun q => realize m (u q)) (rhs m ν (u t) (f t)) t)
    (hve : HasDerivAt (fun q => realize m (v q)) (rhs m ν (v t) (g t)) t)
    (hbg : ‖realize (m+3) (v t)‖ ≤ M) (hdiff : ‖realize m (u t - v t)‖ ≤ 1) :
    ∃ r : ℝ, HasDerivAt (fun q => energyNorm m (realize m (u q - v q)) ^ 2) r t ∧
      r ≤ rate m ν M * energyNorm m (realize m (u t - v t)) ^ 2 +
        forceCost m ν * ‖realize (m-1) (f t - g t)‖ ^ 2 := by
  let d := rhs m ν (u t) (f t) - rhs m ν (v t) (g t)
  have hd : HasDerivAt (fun s => realize m (u s - v s)) d t := by
    simpa only [map_sub, Pi.sub_def] using hue.sub hve
  have hs : ∀ p, divergence (u t - v t : SmoothField) p = 0 := by
    intro p
    rw [ShiftedRemainderFromFree.divergence_sub, hu, hv, sub_zero]
  have h := energyEnvelope_hasDerivAt m (fun s => ((u s - v s : SmoothField) : Plane → Plane))
    (fun s => smooth _) (fun s => periodic _)
    (fun a => multiDerivative m a d) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev m a
      (fun s => ((u s - v s : SmoothField) : Plane → Plane)) (fun s => smooth _)
      (fun s => periodic _) hd)
  refine ⟨2 * energyScale m * ∑ a : MultiIndex m,
    (inner ℂ (multiDerivative m a d) (derivativeField m
      (ofPeriodicPlanar (u t - v t : SmoothField) (smooth _) (periodic _)) a)).re,?_,?_⟩
  · simpa only [energyNorm_realize_sq] using h
  exact pairing_bound m hm hν hM (v t) (u t - v t) (f t - g t) hv hs hbg hdiff d
    (SmoothForcedStability.difference_equation m ν (u t) (v t) (f t) (g t))

private theorem rate_mul_le (m : ℕ) {ν M δ B τ : ℝ} (hν : 0 < ν)
    (hδ : δ ≤ τ) (hB : M * δ ≤ B) :
    rate m ν M * δ ≤ 2 * backgroundCoefficient m B + (selfRate m ν + ν) * τ := by
  have hbg := mul_le_mul_of_nonneg_left hB (backgroundCoefficient_nonneg m zero_le_one)
  have hc := mul_le_mul_of_nonneg_left hδ (add_nonneg (selfRate_nonneg m hν) hν.le)
  unfold rate backgroundCoefficient at *
  linarith

def errorSq (m : ℕ) (f g : ℝ → SmoothField) (t : ℝ) :=
  ‖realize (m-1) (f t - g t)‖ ^ 2

set_option maxHeartbeats 800000 in
/-- One-step Gronwall bound in the fixed derivative-energy norm. -/
theorem gronwall_on (m : ℕ) (hm : 1 ≤ m) {ν δ M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (u v f g : ℝ → SmoothField) (S : Finset ℝ)
    (hu : ContinuousOn (fun t => realize m (u t)) (Icc 0 δ))
    (hv : ContinuousOn (fun t => realize m (v t)) (Icc 0 δ))
    (hdu : ∀ t ∈ Ioo 0 δ, t ∉ S → ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hdv : ∀ t ∈ Ioo 0 δ, t ∉ S → ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hue : ∀ t ∈ Ioo 0 δ, t ∉ S → HasDerivAt (fun q => realize m (u q))
      (rhs m ν (u t) (f t)) t)
    (hve : ∀ t ∈ Ioo 0 δ, t ∉ S → HasDerivAt (fun q => realize m (v q))
      (rhs m ν (v t) (g t)) t)
    (hb : ∀ t ∈ Icc 0 δ, ‖realize (m+3) (v t)‖ ≤ M)
    (hi : IntegrableOn (errorSq m f g) (Icc 0 δ))
    (hg : ∀ t ∈ Ioo 0 δ, t ∉ S → ContinuousAt (errorSq m f g) t)
    {s : ℝ} (hs : s ∈ Icc 0 δ)
    (hsmall : Real.exp (rate m ν M * s) * (energyNorm m (realize m (u 0 - v 0)) ^ 2 +
      forceCost m ν * ∫ t in Icc 0 s, errorSq m f g t) < 1/2) :
    energyNorm m (realize m (u s - v s)) ^ 2 ≤
      Real.exp (rate m ν M * s) * (energyNorm m (realize m (u 0 - v 0)) ^ 2 +
        forceCost m ν * ∫ t in Icc 0 s, errorSq m f g t) := by
  let A := forceCost m ν
  have hA : 0 ≤ A := forceCost_nonneg m hν
  have hδ : 0 ≤ δ := hs.1.trans hs.2
  let E := fun t => energyNorm m (realize m (u t - v t)) ^ 2
  let F := E ∘ clamp δ
  let G := fun t => A * errorSq m f g t
  have hE : ContinuousOn E (Icc 0 δ) := by
    unfold E
    simp only [map_sub]
    exact ((energyNorm_continuous m).comp_continuousOn (hu.sub hv)).pow 2
  have hF : Continuous F := hE.comp_continuous (clamp_continuous δ) (clamp_mem hδ)
  have hsub : Icc 0 s ⊆ Icc 0 δ := Icc_subset_Icc_right hs.2
  have hsub' : Ioo 0 s ⊆ Ioo 0 δ := Ioo_subset_Ioo_right hs.2
  by_contra! hgt
  obtain ⟨η,hle,hη⟩ := exists_between (lt_min hgt hsmall)
  have he : Real.exp (rate m ν M * s) * (F 0 + ∫ t in Icc 0 s, G t) < η := by
    unfold F G
    rw [Function.comp_apply, clamp_eq (left_mem_Icc.mpr hδ), integral_const_mul]
    exact hle
  have hFs : F s < η := by
    refine ScaleContinuity.below_with_initial S hs.1 (rate_nonneg m hν hM)
      (hη.le.trans (min_le_right _ _)) hF (sq_nonneg _) ((hi.mono_set hsub).const_mul A)
      (fun _ => mul_nonneg hA (sq_nonneg _))
      (fun t ht htS => continuousAt_const.mul (hg t (hsub' ht) htS)) ?_ he
    intro t ht htS hdiff
    have ht' := hsub' ht
    have heq : E =ᶠ[𝓝 t] F := (clamp_eventually_eq ht').symm.fun_comp E
    rw [← heq.eq_of_nhds] at hdiff ⊢
    have hn := norm_realize_le_energyNorm m (u t - v t)
    have hd : ‖realize m (u t - v t)‖ ≤ 1 := by
      unfold E at hdiff
      nlinarith
    obtain ⟨r,hr,hr'⟩ := derivative_bound m hm hν u v f g hM
      (hdu t ht' htS) (hdv t ht' htS) (hue t ht' htS)
      (hve t ht' htS) (hb t (Ioo_subset_Icc_self ht')) hd
    exact ⟨r,hr.congr_of_eventuallyEq heq.symm,hr'⟩
  have hE' : E s < η := by simpa only [F,Function.comp_apply,clamp_eq hs] using hFs
  exact (hη.trans_le (min_le_left _ _)).not_ge hE'.le

/-- Explicit one-step comparison for smooth references, with no norm
conversion at intermediate mesh points. -/
theorem gronwall (m : ℕ) (hm : 1 ≤ m) {ν δ M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (u v : Reference ν δ)
    (hb : ∀ t ∈ Icc 0 δ, ‖realize (m+3) (v.state t)‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc 0 δ)
    (hsmall : Real.exp (rate m ν M * s) *
      (energyNorm m (realize m (u.state 0 - v.state 0)) ^ 2 +
      forceCost m ν * ∫ t in Icc 0 s, errorSq m (field u.force) (field v.force) t) < 1/2) :
    energyNorm m (realize m (u.state s - v.state s)) ^ 2 ≤
      Real.exp (rate m ν M * s) * (energyNorm m (realize m (u.state 0 - v.state 0)) ^ 2 +
        forceCost m ν * ∫ t in Icc 0 s, errorSq m (field u.force) (field v.force) t) := by
  have hc := (forceError_continuous (m-1) u v).pow 2
  exact gronwall_on m hm hν hM u.state v.state (field u.force) (field v.force) ∅
    (u.state_continuousOn m) (v.state_continuousOn m)
    (fun t ht _ => u.divergence t (Ioo_subset_Icc_self ht))
    (fun t ht _ => v.divergence t (Ioo_subset_Icc_self ht))
    (fun t ht _ => u.hasDerivAt m t (Ioo_subset_Icc_self ht))
    (fun t ht _ => v.hasDerivAt m t (Ioo_subset_Icc_self ht))
    hb hc.integrableOn_Icc (fun _ _ _ => hc.continuousAt) hs hsmall

set_option maxHeartbeats 800000 in
/-- Uniform on the entire comparison interval, including the switching times
of piecewise smooth controls. Only the comparison state needs a high bound. -/
theorem stable_on (m : ℕ) (hm : 1 ≤ m) {ν : ℝ} (hν : 0 < ν)
    {B τ ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {δ M : ℝ}, 0 < δ → δ ≤ τ → 0 ≤ M → M * δ ≤ B →
      ∀ (u v f g : ℝ → SmoothField) (S : Finset ℝ),
      ContinuousOn (fun t => realize m (u t)) (Icc 0 δ) →
      ContinuousOn (fun t => realize m (v t)) (Icc 0 δ) →
      (∀ t ∈ Ioo 0 δ, t ∉ S → ∀ p, divergence (u t : Plane → Plane) p = 0) →
      (∀ t ∈ Ioo 0 δ, t ∉ S → ∀ p, divergence (v t : Plane → Plane) p = 0) →
      (∀ t ∈ Ioo 0 δ, t ∉ S → HasDerivAt (fun q => realize m (u q))
        (rhs m ν (u t) (f t)) t) →
      (∀ t ∈ Ioo 0 δ, t ∉ S → HasDerivAt (fun q => realize m (v q))
        (rhs m ν (v t) (g t)) t) →
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (v t)‖ ≤ M) →
      IntegrableOn (errorSq m f g) (Icc 0 δ) →
      (∀ t ∈ Ioo 0 δ, t ∉ S → ContinuousAt (errorSq m f g) t) →
      ‖realize m (u 0) - realize m (v 0)‖ < ρ →
      (∫ t in Icc 0 δ, errorSq m f g t) < ρ →
      ∀ s ∈ Icc 0 δ, ‖realize m (u s) - realize m (v s)‖ < ε := by
  let η := min (ε^2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let A := forceCost m ν
  have hA : 0 ≤ A := forceCost_nonneg m hν
  let L := 2 * backgroundCoefficient m B + (selfRate m ν + ν) * τ
  let size := fun r : ℝ => Real.exp L * ((comparisonConstant m * r)^2 + A*r)
  have hc : Continuous size := by unfold size; fun_prop
  have hzero : size 0 < η := by simpa [size] using hη
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, size r < η :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds hzero))
  obtain ⟨ρ,hρ,hsize⟩ := (eventually_mem_nhdsWithin.and hn).exists
  have hρ' : 0 < ρ := hρ
  refine ⟨ρ,hρ,?_⟩
  intro δ M _hδ hδ₁ hM hB u v f g S hu hv hdu hdv hue hve hb hi hg hx hsmall s hs
  let E := fun t => energyNorm m (realize m (u t - v t)) ^ 2
  have hF₀ : E 0 ≤ (comparisonConstant m * ρ)^2 := by
    unfold E
    rw [map_sub]
    exact pow_le_pow_left₀ (energyNorm_nonneg _ _) ((energyNorm_le _ _).trans
      (mul_le_mul_of_nonneg_left hx.le (comparisonConstant_nonneg _))) 2
  have hsub : Icc 0 s ⊆ Icc 0 δ := Icc_subset_Icc_right hs.2
  have he : Real.exp (rate m ν M * s) *
      (E 0 + A * ∫ t in Icc 0 s, errorSq m f g t) < η := by
    have hg' := (setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hsub)).trans hsmall.le
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (add_le_add hF₀
      (mul_le_mul_of_nonneg_left hg' hA)) (Real.exp_pos _).le).trans ?_) hsize
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (rate_mul_le m hν (hs.2.trans hδ₁) ((mul_le_mul_of_nonneg_left hs.2 hM).trans hB)))
      (by positivity)
  have hFs : E s < η := (gronwall_on m hm hν hM u v f g S hu hv hdu hdv hue hve hb hi hg hs
    (he.trans_le (min_le_right _ _))).trans_lt he
  have hend : E s < ε^2 := hFs.trans_le (min_le_left _ _)
  rw [← map_sub]
  apply (norm_realize_le_energyNorm m _).trans_lt
  unfold E at hend
  nlinarith

/-- The same radius works for every pair of forced references with the
stated bounds, even if neither reference is small. -/
theorem stable_uniform (m : ℕ) (hm : 1 ≤ m) {ν : ℝ} (hν : 0 < ν)
    {B τ ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {δ M : ℝ}, 0 < δ → δ ≤ τ → 0 ≤ M → M * δ ≤ B →
      ∀ u v : Reference ν δ,
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (v.state t)‖ ≤ M) →
      ‖realize m (u.state 0) - realize m (v.state 0)‖ < ρ →
      (∫ t in Icc 0 δ, (forceError (m-1) u v t)^2) < ρ →
      ∀ s ∈ Icc 0 δ, ‖realize m (u.state s) - realize m (v.state s)‖ < ε := by
  obtain ⟨ρ,hρ,h⟩ := stable_on m hm hν (B := B) (τ := τ) hε
  refine ⟨ρ,hρ,?_⟩
  intro δ M hδ hδ₁ hM hB u v hb hx hg
  have hc := (forceError_continuous (m-1) u v).pow 2
  exact h hδ hδ₁ hM hB u.state v.state (field u.force) (field v.force) ∅
    (u.state_continuousOn m) (v.state_continuousOn m)
    (fun t ht _ => u.divergence t (Ioo_subset_Icc_self ht))
    (fun t ht _ => v.divergence t (Ioo_subset_Icc_self ht))
    (fun t ht _ => u.hasDerivAt m t (Ioo_subset_Icc_self ht))
    (fun t ht _ => v.hasDerivAt m t (Ioo_subset_Icc_self ht))
    hb hc.integrableOn_Icc (fun _ _ _ => hc.continuousAt) hx hg

theorem stable (m : ℕ) (hm : 1 ≤ m) {ν : ℝ} (hν : 0 < ν)
    {B τ ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {δ M : ℝ}, 0 < δ → δ ≤ τ → 0 ≤ M → M * δ ≤ B →
      ∀ u v : Reference ν δ,
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (v.state t)‖ ≤ M) →
      ‖realize m (u.state 0) - realize m (v.state 0)‖ < ρ →
      (∫ t in Icc 0 δ, (forceError (m-1) u v t)^2) < ρ →
      ‖realize m (u.state δ) - realize m (v.state δ)‖ < ε := by
  obtain ⟨ρ,hρ,h⟩ := stable_uniform m hm hν (B := B) (τ := τ) hε
  exact ⟨ρ,hρ,fun hδ hδ₁ hM hB u v hb hx hg =>
    h hδ hδ₁ hM hB u v hb hx hg _ (right_mem_Icc.mpr hδ.le)⟩

end ControlFoundations.ForcedStability
