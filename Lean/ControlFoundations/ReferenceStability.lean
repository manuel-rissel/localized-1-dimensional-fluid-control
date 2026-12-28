module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ScaleContinuity

/-!
# Uniform stability for smooth forced references on short intervals

The hypotheses control the duration times the high Sobolev bound of
the reference, and the L¹ difference of applied forces. In particular
they allow a common forcing term of order δ⁻² and a parameter-dependent
term of order δ⁻¹ on a time interval of length δ.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ReferenceStability

open FlowAnalysis PhysicalControlReachability PhysicalDifferenceEnergy
open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress PhysicalQuadratic
open ViscousProfiles HigherEnergyEvolution HigherEnergyForcing
open BoundedDerivative FourierSobolevEnergy SobolevLens PeriodicSobolev
open SmoothSobolev CoreTransportSobolev MixedLinearity
open DerivativeEnergyNorm PhysicalForcedReference PhysicalControlWords MeasureTheory
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- Below a first crossing, one factor in the forced energy pairing
is bounded by one. Retaining this linear dependence on the force avoids
loss of uniformity on shrinking intervals. -/
theorem derivative_bound (m : ℕ) (hm : 4 ≤ m) {ν : ℝ} (hν : 0 ≤ ν)
    (u v f g : ℝ → SmoothField) {t M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hue : HasDerivAt (fun q => realize m (u q)) (rhs m ν (u t) (f t)) t)
    (hve : HasDerivAt (fun q => realize m (v q)) (rhs m ν (v t) (g t)) t)
    (hbg : ‖realize (m+3) (v t)‖ ≤ M) (hdiff : ‖realize m (u t - v t)‖ ≤ 1) :
    ∃ r : ℝ, HasDerivAt (fun q => energyNorm m (realize m (u q - v q)) ^ 2) r t ∧
      r ≤ 2 * stabilityRate m M 1 * energyNorm m (realize m (u t - v t)) ^ 2 +
        2 * forcingCoefficient m 1 * ‖realize m (f t - g t)‖ := by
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
  have hp := forced_high_pairing_bound m hm (v t) (u t - v t : SmoothField)
    (smooth _) (smooth _) (periodic _) (periodic _) hv hs d
    (projection (m : ℝ) (realize m (f t - g t))) (δ := 1) (by norm_num) hν
    (by simpa only [one_smul, mixed, viscosity, convection] using
      SmoothForcedStability.difference_equation m ν (u t) (v t) (f t) (g t))
  have hN : (0:ℝ) ≤ 1 := zero_le_one
  have hA := backgroundCoefficient_nonneg m hM
  have hC := cubicCoefficient_nonneg m
  have hAm : backgroundCoefficient m ‖realize (m + 3) (v t)‖ ≤
      backgroundCoefficient m M := by
    unfold backgroundCoefficient
    exact mul_le_mul_of_nonneg_left hbg
      (mul_nonneg (mul_nonneg (energyScale_nonneg m) (Nat.cast_nonneg _))
        (FixedBackgroundEnergy.backgroundEnergyConstant_nonneg m))
  have hcontrol := energyEnvelope_controls_norm m (u t - v t : SmoothField) (smooth _) (periodic _)
  rw [← energyNorm_realize_sq] at hcontrol
  change ‖realize m (u t - v t)‖ ^ 2 ≤
    energyNorm m (realize m (u t - v t)) ^ 2 at hcontrol
  have hcubic : ‖realize m (u t - v t)‖ ^ 3 ≤
      1 * ‖realize m (u t - v t)‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hdiff
      (sq_nonneg ‖realize m (u t - v t)‖)]
  change _ ≤ 2 * backgroundCoefficient m ‖realize (m + 3) (v t)‖ *
      ‖realize m (u t - v t)‖ ^ 2 +
      2 * 1 * cubicCoefficient m * ‖realize m (u t - v t)‖ ^ 3 +
      2 * ‖realize m (u t - v t)‖ * forcingCoefficient m ‖projection (m : ℝ) (realize m (f t - g t))‖ at hp
  let x := realize m (f t - g t)
  have hn : ‖projection (m : ℝ) x‖ ≤ ‖x‖ := projection_norm_le _ x
  have hx : forcingCoefficient m ‖projection (m : ℝ) x‖ ≤ forcingCoefficient m 1 * ‖x‖ := by
    simpa only [forcingCoefficient,mul_one] using
      (mul_le_mul_of_nonneg_left hn
        (forcingCoefficient_nonneg m zero_le_one))
  have hf := (mul_le_of_le_one_left (forcingCoefficient_nonneg m (norm_nonneg
    (projection (m : ℝ) x))) hdiff).trans hx
  unfold x at hf
  have ha := mul_le_mul_of_nonneg_right hAm (sq_nonneg ‖realize m (u t - v t)‖)
  have hb := mul_le_mul_of_nonneg_left hcubic hC
  have he := mul_le_mul_of_nonneg_left hcontrol
    (add_nonneg hA (mul_nonneg hC hN))
  unfold stabilityRate
  nlinarith

private theorem rate_le (m : ℕ) {M δ B τ : ℝ} (hδ : δ ≤ τ) (hB : M*δ ≤ B) :
    2 * stabilityRate m M 1 * δ ≤ 2 * stabilityRate m B τ := by
  have hbg : backgroundCoefficient m 1 * (M*δ) ≤ backgroundCoefficient m 1 * B :=
    mul_le_mul_of_nonneg_left hB (backgroundCoefficient_nonneg m zero_le_one)
  have hc := mul_le_mul_of_nonneg_left hδ (cubicCoefficient_nonneg m)
  unfold stabilityRate backgroundCoefficient at *
  linarith

def forceError (m : ℕ) {ν T : ℝ} (u v : Reference ν T) (t : ℝ) :=
  ‖realize m (field u.force t - field v.force t)‖

theorem forceError_continuous (m : ℕ) {ν T : ℝ} (u v : Reference ν T) :
    Continuous (forceError m u v) := by
  unfold forceError
  simp only [map_sub]
  exact ((field_contDiff u.force m).continuous.sub
    (field_contDiff v.force m).continuous).norm

set_option maxHeartbeats 800000 in
/-- A two-input estimate independent of the duration under a bound on
Mδ. The references need only satisfy the differential equation on their
respective time interval. -/
theorem stable (m : ℕ) (hm : 4 ≤ m) {ν : ℝ} (hν : 0 ≤ ν)
    {B τ ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {δ M : ℝ}, 0 < δ → δ ≤ τ → 0 ≤ M → M*δ ≤ B →
      ∀ u v : Reference ν δ,
      (∀ t ∈ Icc 0 δ, ‖realize (m+3) (v.state t)‖ ≤ M) →
      ‖realize m (u.state 0) - realize m (v.state 0)‖ < ρ →
      (∫ t in Icc 0 δ, forceError m u v t) < ρ →
      ‖realize m (u.state δ) - realize m (v.state δ)‖ < ε := by
  let η := min (ε^2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let A := 2 * forcingCoefficient m 1
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (forcingCoefficient_nonneg m zero_le_one)
  let size := fun r : ℝ => Real.exp (2 * stabilityRate m B τ) *
    ((comparisonConstant m * r)^2 + A*r)
  have hc : Continuous size := by unfold size; fun_prop
  have hzero : size 0 < η := by simpa [size] using hη
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, size r < η :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds hzero))
  obtain ⟨ρ,hρ,hsize⟩ := (eventually_mem_nhdsWithin.and hn).exists
  have hρ' : 0 < ρ := hρ
  refine ⟨ρ,hρ,?_⟩
  intro δ M hδ hδ₁ hM hB u v hb hx hg
  let E := fun t => energyNorm m (realize m (u.state t - v.state t)) ^ 2
  let F := E ∘ clamp δ
  let G := fun t => A * forceError m u v t
  have hG : Continuous G := continuous_const.mul (forceError_continuous m u v)
  have hE : ContinuousOn E (Icc 0 δ) := by
    unfold E
    simp only [map_sub]
    exact ((energyNorm_continuous m).comp_continuousOn
      ((u.state_continuousOn m).sub (v.state_continuousOn m))).pow 2
  have hF : Continuous F := hE.comp_continuous (clamp_continuous δ) (clamp_mem hδ.le)
  have hF₀ : F 0 ≤ (comparisonConstant m * ρ)^2 := by
    unfold F E
    rw [Function.comp_apply,clamp_eq (left_mem_Icc.mpr hδ.le),map_sub]
    exact pow_le_pow_left₀ (energyNorm_nonneg _ _) ((energyNorm_le _ _).trans
      (mul_le_mul_of_nonneg_left hx.le (comparisonConstant_nonneg _))) 2
  have he : Real.exp (2*stabilityRate m M 1 * δ) * (F 0 + ∫ t in Icc 0 δ, G t) < η := by
    unfold G
    rw [integral_const_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (add_le_add hF₀
      (mul_le_mul_of_nonneg_left hg.le hA)) (Real.exp_pos _).le).trans ?_) hsize
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (rate_le m hδ₁ hB)) (by positivity)
  have hFδ : F δ < η := by
    refine ScaleContinuity.below_with_initial ∅ hδ.le
      (mul_nonneg (by norm_num) (stabilityRate_nonneg m hM zero_le_one))
      (min_le_right _ _) hF (sq_nonneg _) hG.integrableOn_Icc
      (fun _ => mul_nonneg hA (norm_nonneg _)) (fun _ _ _ => hG.continuousAt) ?_ he
    intro t ht _ hdiff
    have heq : E =ᶠ[𝓝 t] F := (clamp_eventually_eq ht).symm.fun_comp E
    rw [← heq.eq_of_nhds] at hdiff ⊢
    have hn := norm_realize_le_energyNorm m (u.state t - v.state t)
    have hd : ‖realize m (u.state t - v.state t)‖ ≤ 1 := by
      unfold E at hdiff
      nlinarith
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨r,hr,hr'⟩ := derivative_bound m hm hν u.state v.state (field u.force)
      (field v.force) hM (u.divergence t ht') (v.divergence t ht') (u.hasDerivAt m t ht')
      (v.hasDerivAt m t ht') (hb t ht') hd
    exact ⟨r,hr.congr_of_eventuallyEq heq.symm,hr'⟩
  have hend : E δ < ε^2 := by
    rw [show E δ = F δ by rw [show F = E ∘ clamp δ from rfl,Function.comp_apply,
      clamp_eq (right_mem_Icc.mpr hδ.le)]]
    exact hFδ.trans_le (min_le_left _ _)
  rw [← map_sub]
  apply (norm_realize_le_energyNorm m _).trans_lt
  unfold E at hend
  nlinarith

end ControlFoundations.ReferenceStability
