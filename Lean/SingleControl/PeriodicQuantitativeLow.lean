module
public import SingleControl.TorusEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform energy and enstrophy bounds with a positive viscosity floor -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}
open ControlFoundations TorusSobolev PhysicalControlReachability
open PhysicalEnergy PhysicalEnergyEvolution PhysicalQuadratic EnstrophyEvolution
open ViscousProfiles PhysicalStress FourierGalerkinDerivatives

private theorem budget (hl : 0 < l) (m : ℕ) (M F K d q : ℝ)
    (hK : 0 ≤ K) (hd : 0 < d) (hq : 0 ≤ q)
    (E : SmoothField → ℝ) (R : ℝ → SmoothField → SmoothField → ℝ)
    (hn : ∀ u, 0 ≤ E u)
    (hl : ∀ u, ‖realize m u‖ ^ 2 ≤ 3 * E u)
    (hu : ∀ u, E u ≤ K * ‖realize m u‖ ^ 2)
    (he : ∀ ν, l ≤ ν → ∀ (v : Reference ν T) (t : ℝ), t ∈ Icc 0 T →
      HasDerivAt (fun s => E (v.state s)) (R ν (v.state t) (field v.force t)) t)
    (hr : ∀ ν, l ≤ ν → ∀ (u f : SmoothField), (∀ p, divergence (u : (ℝ × ℝ) → ℝ × ℝ) p = 0) →
      R ν u f + d * ‖realize (m+1) u‖ ^ 2 ≤ (1 + l) * E u + q * ‖realize 0 f‖ ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν, l ≤ ν → ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize m (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize 0 (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B := by
  let C := Real.exp ((1 + l) * T) * (K * M + q * F)
  refine ⟨max 0 (max (3 * C) (C / d)), le_max_left _ _, ?_⟩
  intro ν hν v a ha hM hF
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha.1 le_rfl
  have hc : ContinuousOn (fun t => E (v.state t)) (Icc a T) :=
    fun t ht => (he ν hν v t (hsub ht)).continuousAt.continuousWithinAt
  have hHi : IntegrableOn (fun t => ‖realize (m+1) (v.state t)‖ ^ 2) (Icc a T) :=
    (((v.state_continuousOn (m+1)).mono hsub).norm.pow 2).integrableOn_compact isCompact_Icc
  have hFi : IntegrableOn (fun t => ‖realize 0 (field v.force t)‖ ^ 2) (Icc a T) :=
    ((field_contDiff v.force 0).continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have bound (t : ℝ) (ht : t ∈ Icc a T) :
      E (v.state t) + d * (∫ s in Icc a t, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ C := by
    have h := ForcedEnergyEstimate.dissipative_gronwall ∅ hc (hn _)
      (E' := fun t => R ν (v.state t) (field v.force t))
      (A := fun _ => 1 + l)
      (H := fun s => d * ‖realize (m+1) (v.state s)‖ ^ 2)
      (F := fun s => q * ‖realize 0 (field v.force s)‖ ^ 2)
      (fun s hs _ => he ν hν v s (hsub (mem_Icc_of_Ioo hs)))
      (continuousOn_const.integrableOn_compact isCompact_Icc)
      (hHi.const_mul d) (hFi.const_mul q)
      (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
      (fun _ _ _ => continuousAt_const)
      (fun s hs _ => continuousAt_const.mul
        ((v.state_continuousAt (m+1) (hsub (mem_Icc_of_Ioo hs))).norm.pow 2))
      (fun _ _ _ => continuousAt_const.mul
        ((field_contDiff v.force 0).continuous.continuousAt.norm.pow 2))
      (fun s hs _ => hr ν hν _ _ (v.divergence s (hsub (mem_Icc_of_Ioo hs)))) ht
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
theorem l2_bounds (hl : 0 < l) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν, l ≤ ν → ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize 0 (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize 0 (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize 0 (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize 1 (v.state s)‖ ^ 2) ≤ B := by
  refine budget hl 0 M F 1 (l / 3) 1 zero_le_one (by positivity) zero_le_one
    (fun u => ‖velocity u‖ ^ 2) rate₀ (fun _ => sq_nonneg _) ?_ ?_ (fun _ _ => deriv₀) ?_
  · intro u
    rw [velocity_norm]
    linarith only [sq_nonneg ‖realize 0 u‖]
  · intro u
    rw [velocity_norm, one_mul]
  · intro ν hν u f hu
    have h := rate₀_le ν u f hu
    have hD := mul_le_mul_of_nonneg_left (SobolevEllipticEnergy.h1_norm_sq_le u) hl.le
    have hG := mul_nonneg hl.le (gradientEnergy_nonneg u)
    rw [← velocity_norm f]
    nlinarith only [h,hD,hG,mul_le_mul_of_nonneg_right hν (gradientEnergy_nonneg u)]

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
theorem h1_bounds (hl : 0 < l) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν, l ≤ ν → ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize 1 (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize 0 (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize 1 (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize 2 (v.state s)‖ ^ 2) ≤ B := by
  refine budget hl 1 M F (1 + 2 * (2 * Real.pi) ^ 2) (l / 2) (1 + l⁻¹)
    (by positivity) (by positivity) (by positivity)
    (fun u => ‖velocity u‖ ^ 2 + gradientEnergy u) rate₁
    (fun u => add_nonneg (sq_nonneg _) (gradientEnergy_nonneg u))
    SobolevEllipticEnergy.h1_norm_sq_le ?_ (fun _ _ => deriv₁) ?_
  · intro u
    have h := lowerNat_norm_le 0 1 (by decide) (realize 1 u)
    rw [lowerNat_realize] at h
    rw [add_mul, one_mul, velocity_norm]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h 2) (ForcedEnergyEstimate.gradient_le u)
  · intro ν hν u f hu
    have h := rate₀_le ν u f hu
    have hD := mul_le_mul_of_nonneg_left (SobolevEllipticEnergy.h2_norm_sq_le u) hl.le
    have hG := gradientEnergy_nonneg u
    have hA := gradientEnergy_rate_bound hl u f
    change rate₁ ν u f + l / 2 * ‖realize 2 u‖ ^ 2 ≤ _
    rw [← velocity_norm f, rate₁]
    nlinarith only [h,hD,hG,hA,mul_nonneg hl.le hG,
      mul_le_mul_of_nonneg_right hν hG,mul_le_mul_of_nonneg_right hν (sq_nonneg ‖stokes u‖)]


end SingleControl.PeriodicQuantitative
