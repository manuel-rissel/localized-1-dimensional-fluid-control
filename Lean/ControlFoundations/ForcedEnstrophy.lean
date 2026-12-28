module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedEnergyEstimate
public import FlowAnalysis.FourierGalerkinDerivatives
public import FlowAnalysis.SobolevEllipticEnergy
public import FlowAnalysis.AveragedEnergyStart

@[expose] public section

/-!
# Energy and enstrophy bounds from time-integrated forcing

A uniform bound on the L² space-time norm of the force suffices for
propagation of an H¹ bound and for instantaneous regularization from L²
to H¹. The estimates include the spatial mean.
-/

noncomputable section

namespace ControlFoundations.ForcedEnstrophy

open FlowAnalysis Set MeasureTheory RealSmoothSobolev TorusSobolev
open PhysicalForcedReference PhysicalSobolevLowering PhysicalControlReachability
open PhysicalEnergy PhysicalEnergyEvolution PhysicalQuadratic EnstrophyEvolution
open ViscousProfiles PhysicalStress FourierGalerkinDerivatives

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {ν T : ℝ}

private theorem budget (hν : 0 < ν) (m : ℕ) (M F K d q : ℝ)
    (hK : 0 ≤ K) (hd : 0 < d) (hq : 0 ≤ q)
    (E : SmoothField → ℝ) (R : SmoothField → SmoothField → ℝ)
    (hn : ∀ u, 0 ≤ E u)
    (hl : ∀ u, ‖realize m u‖ ^ 2 ≤ 3 * E u)
    (hu : ∀ u, E u ≤ K * ‖realize m u‖ ^ 2)
    (he : ∀ (v : Reference ν T) (t : ℝ), t ∈ Icc 0 T →
      HasDerivAt (fun s => E (v.state s)) (R (v.state t) (field v.force t)) t)
    (hr : ∀ (u f : SmoothField), (∀ p, divergence (u : (ℝ × ℝ) → ℝ × ℝ) p = 0) →
      R u f + d * ‖realize (m+1) u‖ ^ 2 ≤ (1 + ν) * E u + q * ‖realize 0 f‖ ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize m (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize 0 (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B := by
  let C := Real.exp ((1 + ν) * T) * (K * M + q * F)
  refine ⟨max 0 (max (3 * C) (C / d)), le_max_left _ _, ?_⟩
  intro v a ha hM hF
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha.1 le_rfl
  have hc : ContinuousOn (fun t => E (v.state t)) (Icc a T) :=
    fun t ht => (he v t (hsub ht)).continuousAt.continuousWithinAt
  have hHi : IntegrableOn (fun t => ‖realize (m+1) (v.state t)‖ ^ 2) (Icc a T) :=
    (((v.state_continuousOn (m+1)).mono hsub).norm.pow 2).integrableOn_compact isCompact_Icc
  have hFi : IntegrableOn (fun t => ‖realize 0 (field v.force t)‖ ^ 2) (Icc a T) :=
    ((field_contDiff v.force 0).continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have bound (t : ℝ) (ht : t ∈ Icc a T) :
      E (v.state t) + d * (∫ s in Icc a t, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ C := by
    have h := ForcedEnergyEstimate.dissipative_gronwall ∅ hc (hn _)
      (E' := fun t => R (v.state t) (field v.force t))
      (A := fun _ => 1 + ν)
      (H := fun s => d * ‖realize (m+1) (v.state s)‖ ^ 2)
      (F := fun s => q * ‖realize 0 (field v.force s)‖ ^ 2)
      (fun s hs _ => he v s (hsub (mem_Icc_of_Ioo hs)))
      (continuousOn_const.integrableOn_compact isCompact_Icc)
      (hHi.const_mul d) (hFi.const_mul q)
      (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
      (fun _ _ _ => continuousAt_const)
      (fun s hs _ => continuousAt_const.mul
        ((v.state_continuousAt (m+1) (hsub (mem_Icc_of_Ioo hs))).norm.pow 2))
      (fun _ _ _ => continuousAt_const.mul
        ((field_contDiff v.force 0).continuous.continuousAt.norm.pow 2))
      (fun s hs _ => hr _ _ (v.divergence s (hsub (mem_Icc_of_Ioo hs)))) ht
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm (T - a),
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ha.2,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
    apply h.trans
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ ha.1) (by positivity)))
      (add_le_add ((hu _).trans (mul_le_mul_of_nonneg_left hM hK))
        (mul_le_mul_of_nonneg_left hF hq))
      (add_nonneg (hn _) (mul_nonneg hq (integral_nonneg (fun _ => sq_nonneg _))))
      (Real.exp_pos _).le
  constructor
  · intro t ht
    have hc' : E (v.state t) ≤ C :=
      (le_add_of_nonneg_right (mul_nonneg hd.le
        (integral_nonneg (fun _ => sq_nonneg _)))).trans (bound t ht)
    exact (hl _).trans ((mul_le_mul_of_nonneg_left hc' (by norm_num)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    rw [le_div_iff₀ hd, mul_comm]
    exact (le_add_of_nonneg_left (hn _)).trans (bound T ⟨ha.2, le_rfl⟩)

private def rate₀ (ν : ℝ) (u f : SmoothField) : ℝ :=
  2 * (inner ℂ (rhs 0 ν u f).val (velocity u)).re

private theorem deriv₀ (v : Reference ν T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => ‖velocity (v.state s)‖ ^ 2)
      (rate₀ ν (v.state t) (field v.force t)) t :=
  norm_sq_hasDerivAt (((TorusSobolev.inclusion ((0 : ℕ) : ℝ)
    (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (v.hasDerivAt 0 t ht))

private theorem rate₀_le (ν : ℝ) (u f : SmoothField)
    (hu : ∀ p, divergence (u : (ℝ × ℝ) → ℝ × ℝ) p = 0) :
    rate₀ ν u f + 2 * ν * gradientEnergy u ≤ ‖velocity u‖ ^ 2 + ‖velocity f‖ ^ 2 := by
  have hc : inner ℂ (selfConvection 0 u (smooth _) (periodic _)).val (velocity u) = 0 :=
    selfConvection_inner_zero 0 u (smooth _) (periodic _) hu
  have hA : (inner ℂ (viscousSobolev 0 u (smooth _) (periodic _)).val (velocity u)).re =
      gradientEnergy u :=
    viscousSobolev_dissipation 0 u (smooth _) (periodic _)
  change 2 * (inner ℂ
    (TorusFourier.leray (velocity f) - ν • (viscousSobolev 0 u (smooth _) (periodic _)).val -
      (selfConvection 0 u (smooth _) (periodic _)).val)
    (velocity u)).re + _ ≤ _
  rw [inner_sub_left, inner_sub_left, Complex.sub_re, Complex.sub_re,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul, hc, Complex.zero_re, hA]
  have hf := (le_abs_self _).trans ((PhysicalEnergyEvolution.abs_real_inner_le_norm
    (TorusFourier.leray (velocity f)) (velocity u)).trans
    (mul_le_mul_of_nonneg_right (TorusFourier.leray_norm_le _) (norm_nonneg _)))
  nlinarith only [hf, sq_nonneg (‖velocity u‖ - ‖velocity f‖)]

private theorem velocity_norm (u : SmoothField) : ‖velocity u‖ = ‖realize 0 u‖ :=
  (SobolevScale.norm_ofSmoothVector_zero (smoothQuotient u)).symm

/-- Uniform L² and integrated H¹ bounds from an integrated L² force. -/
theorem l2_bounds (hν : 0 < ν) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize 0 (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize 0 (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize 0 (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize 1 (v.state s)‖ ^ 2) ≤ B := by
  refine budget hν 0 M F 1 (ν / 3) 1 zero_le_one (by positivity) zero_le_one
    (fun u => ‖velocity u‖ ^ 2) (rate₀ ν) (fun _ => sq_nonneg _) ?_ ?_ deriv₀ ?_
  · intro u
    rw [velocity_norm]
    linarith only [sq_nonneg ‖realize 0 u‖]
  · intro u
    rw [velocity_norm, one_mul]
  · intro u f hu
    have h := rate₀_le ν u f hu
    have hD := mul_le_mul_of_nonneg_left (SobolevEllipticEnergy.h1_norm_sq_le u) hν.le
    have hG := mul_nonneg hν.le (gradientEnergy_nonneg u)
    rw [← velocity_norm f]
    nlinarith only [h, hD, hG]

private def rate₁ (ν : ℝ) (u f : SmoothField) : ℝ :=
  rate₀ ν u f + (2 * (inner ℂ (velocity f) (stokes u)).re - 2 * ν * ‖stokes u‖ ^ 2)

private theorem deriv₁ (v : Reference ν T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => ‖velocity (v.state s)‖ ^ 2 + gradientEnergy (v.state s))
      (rate₁ ν (v.state t) (field v.force t)) t := by
  have hd := v.hasDerivAt 1 t ht
  rw [← realize_rhsField] at hd
  exact (deriv₀ v t ht).fun_add (ns_gradientEnergy_hasDerivAt hd (v.divergence t ht)
    (by rw [realize_rhsField]))

/-- Uniform H¹ and integrated H² bounds. The starting time can vary. -/
theorem h1_bounds (hν : 0 < ν) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize 1 (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize 0 (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize 1 (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize 2 (v.state s)‖ ^ 2) ≤ B := by
  refine budget hν 1 M F (1 + 2 * (2 * Real.pi) ^ 2) (ν / 2) (1 + ν⁻¹)
    (by positivity) (by positivity) (by positivity)
    (fun u => ‖velocity u‖ ^ 2 + gradientEnergy u) (rate₁ ν)
    (fun u => add_nonneg (sq_nonneg _) (gradientEnergy_nonneg u))
    SobolevEllipticEnergy.h1_norm_sq_le ?_ deriv₁ ?_
  · intro u
    have h := lowerNat_norm_le 0 1 (by decide) (realize 1 u)
    rw [lowerNat_realize] at h
    rw [add_mul, one_mul, velocity_norm]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h 2) (ForcedEnergyEstimate.gradient_le u)
  · intro u f hu
    have h := rate₀_le ν u f hu
    have hD := mul_le_mul_of_nonneg_left (SobolevEllipticEnergy.h2_norm_sq_le u) hν.le
    have hG := gradientEnergy_nonneg u
    have hA := gradientEnergy_rate_bound hν u f
    change rate₁ ν u f + ν / 2 * ‖realize 2 u‖ ^ 2 ≤ _
    rw [← velocity_norm f, rate₁]
    nlinarith only [h, hD, hG, hA, mul_nonneg hν.le hG]

private theorem integral_subinterval {E : ℝ → ℝ} {a t : ℝ}
    (hc : ContinuousOn E (Icc a T)) (hn : ∀ s, 0 ≤ E s) (ht : t ∈ Icc a T) :
    (∫ s in Icc t T, E s) ≤ ∫ s in Icc a T, E s := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.2, ← intervalIntegral.integral_of_le (ht.1.trans ht.2)]
  exact AveragedEnergyStart.subinterval_integral_le hc (fun s _ => hn s) ht.1 ht.2 le_rfl

/-- Uniform regularization after any fixed positive delay. -/
theorem delayed_h1_bounds (hν : 0 < ν) (hT : 0 < T) {a : ℝ} (ha : a ∈ Ioc 0 T) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Reference ν T),
      ‖realize 0 (v.state 0)‖ ^ 2 ≤ M →
      (∫ s in Icc (0 : ℝ) T, ‖realize 0 (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize 1 (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize 2 (v.state s)‖ ^ 2) ≤ B := by
  obtain ⟨D, _, hD⟩ := l2_bounds (T := T) hν M F
  obtain ⟨B, hB, hb⟩ := h1_bounds (T := T) hν (D / (a - 0)) F
  refine ⟨B, hB, ?_⟩
  intro v hM hF
  have hi := (hD v 0 ⟨le_rfl, hT.le⟩ hM hF).2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le] at hi
  obtain ⟨t, ht, hs⟩ := AveragedEnergyStart.exists_early_controlled_value ha.1 ha.2
    ((v.state_continuousOn 1).norm.pow 2) (fun _ _ => sq_nonneg _) hi
  have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ha.2⟩
  have hF' := (integral_subinterval
    ((field_contDiff v.force 0).continuous.norm.pow 2).continuousOn
    (fun _ => sq_nonneg _) ht').trans hF
  obtain ⟨h₁, h₂⟩ := hb v t ht' hs hF'
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  exact ⟨fun s h => h₁ s ⟨ht.2.trans h.1, h.2⟩,
    (integral_subinterval (((v.state_continuousOn 2).mono hsub).norm.pow 2)
      (fun _ => sq_nonneg _) ⟨ht.2, ha.2⟩).trans h₂⟩

end ControlFoundations.ForcedEnstrophy
