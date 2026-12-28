module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughTrajectoryUniqueness
public import FlowAnalysis.RoughEnergySpace
public import FlowAnalysis.SmoothForcedStability
public import FlowAnalysis.PhysicalForcedReference

@[expose] public section

/-!
# Stability in the energy norm with two distinct physical forces

Ladyzhenskaya interpolation at half the viscosity leaves a coercive
term for the difference of the velocities. The exponential factor
only uses the time integral of one squared H¹ norm. The error in the
unprojected forces is measured in L² in both space and time.
-/

noncomputable section

namespace ControlFoundations.ForcedEnergyEstimate

open FlowAnalysis Set MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalEnergy PhysicalEnergyEvolution PhysicalDifferenceEnergy PhysicalLadyzhenskaya
open PhysicalControlReachability PhysicalStress PhysicalScaling PhysicalQuadratic ViscousProfiles
open SobolevLens PhysicalSobolevLowering RealOrderPhysicalTrajectories CoreTransportSobolev
open TorusSmooth SmoothSobolev PhysicalForcedReference

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

abbrev Plane := ℝ × ℝ

def rate (ν : ℝ) : ℝ :=
  2 * (8 * LadyzhenskayaEnergyComparison.constant * (2 * (2 * Real.pi) ^ 2) / (ν / 2))

theorem rate_nonneg {ν : ℝ} (hν : 0 < ν) : 0 ≤ rate ν := by
  have := LadyzhenskayaEnergyComparison.constant_nonneg
  unfold rate
  positivity

theorem gradient_le (u : SmoothField) :
    gradientEnergy u ≤ 2 * (2 * Real.pi) ^ 2 * ‖realize 1 u‖ ^ 2 := by
  have h (j : Fin 2) : ‖coordinateL2 (ofPeriodicPlanar u (smooth u) (periodic u)) j‖ ^ 2 ≤
      (2 * Real.pi * ‖realize 1 u‖) ^ 2 := by
    have he : coordinateL2 (ofPeriodicPlanar u (smooth u) (periodic u)) j =
        BoundedDerivative.wordDerivative 1 [j] (by simp) (realize 1 u) :=
      (BoundedDerivative.wordDerivative_ofSmoothVector 1 [j] (by simp)
        (ofPeriodicPlanar u (smooth _) (periodic _))).symm
    rw [he]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa using BoundedDerivative.wordDerivative_norm_le 1 [j] (by simp) (realize 1 u)
  unfold gradientEnergy
  nlinarith only [h 0, h 1]

theorem h1_le (u : SmoothField) :
    ‖realize 1 u‖ ^ 2 ≤ 3 * (‖(realize 0 u).val‖ ^ 2 + gradientEnergy u) := by
  have h := SobolevProductEstimates.norm_sq_le_three_derivatives 1
    (ofPeriodicPlanar u (smooth _) (periodic _))
  simp only [pow_one, List.replicate_succ, List.replicate_zero] at h
  change ‖ofSmoothVector 1 (ofPeriodicPlanar u (smooth _) (periodic _))‖ ^ 2 ≤ _
  simpa only [gradientEnergy, coordinateL2, realize_underlying, add_assoc] using h

/-- A pointwise estimate with one half of the viscous dissipation retained. -/
theorem energy_derivative_bound {ν : ℝ} (hν : 0 < ν) (u v f g : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    2 * (inner ℂ (rhs 0 ν u f - rhs 0 ν v g).val (realize 0 (u - v)).val).re +
      ν / 3 * ‖realize 1 (u - v)‖ ^ 2 ≤
      (1 + 2 * ν + rate ν * ‖realize 1 v‖ ^ 2) * ‖(realize 0 (u - v)).val‖ ^ 2 +
        ‖(realize 0 (f - g)).val‖ ^ 2 := by
  have hd : ∀ p, divergence (u - v : SmoothField) p = 0 := by
    intro p
    rw [ShiftedRemainderFromFree.divergence_sub, hu, hv, sub_zero]
  have heq := congrArg (fun q : Sobolev ((0 : ℕ) : ℝ) => q.val)
    (SmoothForcedStability.difference_equation 0 ν u v f g)
  have hh := congrArg (fun z : TorusL2 => (inner ℂ z (realize 0 (u - v)).val).re) heq
  change (inner ℂ ((rhs 0 ν u f - rhs 0 ν v g).val + (mixed 0 v (u - v)).val +
    ν • (viscosity 0 (u - v)).val + (convection 0 (u - v)).val)
      (realize 0 (u - v)).val).re = (inner ℂ
        (projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val (realize 0 (u - v)).val).re at hh
  have ha : (inner ℂ (viscosity 0 (u - v)).val (realize 0 (u - v)).val).re =
      gradientEnergy (u - v) :=
    viscousSobolev_dissipation 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))
  have hb : (inner ℂ (convection 0 (u - v)).val (realize 0 (u - v)).val).re = 0 := by
    change (inner ℂ (selfConvection 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))).val
      (planarSobolev 0 (u - v : SmoothField) (smooth (u - v)) (periodic (u - v))).val).re = 0
    rw [selfConvection_inner_zero 0 (u - v : SmoothField)
      (smooth (u - v)) (periodic (u - v)) hd, Complex.zero_re]
  simp only [inner_add_left, Complex.add_re, inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul,
    ha, hb, add_zero] at hh
  have hp : ‖(projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val‖ ≤ ‖(realize 0 (f - g)).val‖ := by
    rw [projection_underlying]
    exact leray_norm_le _
  have hf := (le_abs_self _).trans ((PhysicalEnergyEvolution.abs_real_inner_le_norm
    (projection ((0 : ℕ) : ℝ) (realize 0 (f - g))).val (realize 0 (u - v)).val).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
  have hy := (neg_le_abs _).trans
    (RoughTrajectoryUniqueness.projectedMixed_abs_bound (half_pos hν) v (u - v) hv hd)
  have hc : 2 * (8 * LadyzhenskayaEnergyComparison.constant * gradientEnergy v / (ν / 2)) ≤
      rate ν * ‖realize 1 v‖ ^ 2 := by
    unfold rate
    rw [mul_assoc 2 (_ / _) (‖_‖ ^ 2), div_mul_eq_mul_div, mul_assoc (8 * _) (2 * _)]
    have := LadyzhenskayaEnergyComparison.constant_nonneg
    gcongr
    exact gradient_le _
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖(realize 0 (u - v)).val‖)
  have hw := mul_le_mul_of_nonneg_left (h1_le (u - v)) hν.le
  nlinarith only [hh, hf, hy, hc', hw, sq_nonneg (‖(realize 0 (f - g)).val‖ -
    ‖(realize 0 (u - v)).val‖)]


private theorem prefix_le {a T t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Icc a T)
    (hf : IntegrableOn f (Icc a T)) (hn : ∀ s, 0 ≤ f s) :
    (∫ s in a..t, f s) ≤ ∫ s in a..T, f s := by
  apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
  · exact Filter.Eventually.of_forall hn
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mpr hf

private theorem primitive_continuous {a T : ℝ} {f : ℝ → ℝ} (hT : a ≤ T)
    (hf : IntegrableOn f (Icc a T)) :
    ContinuousOn (fun t => ∫ s in a..t, f s) (Icc a T) := by
  rw [← uIcc_of_le hT] at hf ⊢
  exact intervalIntegral.continuousOn_primitive_interval hf

private theorem primitive_deriv {a T t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Ioo a T)
    (hf : IntegrableOn f (Icc a T)) (hc : ContinuousAt f t) :
    HasDerivAt (fun x => ∫ s in a..x, f s) (f t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
      (hf.mono_set (Icc_subset_Icc le_rfl ht.2.le))
  · exact ⟨Icc a T, Icc_mem_nhds ht.1 ht.2, hf.aestronglyMeasurable⟩
  · exact hc

/-- Add the accumulated dissipation and the remaining forcing budget
to the energy before applying Gronwall. The integrands need only be
continuous off a finite set in the open interval. -/
theorem dissipative_gronwall {a T : ℝ} (S : Finset ℝ)
    {E E' A H F : ℝ → ℝ} (hE : ContinuousOn E (Icc a T)) (hn : 0 ≤ E a)
    (hd : ∀ s ∈ Ioo a T, s ∉ S → HasDerivAt E (E' s) s)
    (hA : IntegrableOn A (Icc a T)) (hH : IntegrableOn H (Icc a T))
    (hF : IntegrableOn F (Icc a T))
    (hAn : ∀ s, 0 ≤ A s) (hHn : ∀ s, 0 ≤ H s) (hFn : ∀ s, 0 ≤ F s)
    (hAc : ∀ s ∈ Ioo a T, s ∉ S → ContinuousAt A s)
    (hHc : ∀ s ∈ Ioo a T, s ∉ S → ContinuousAt H s)
    (hFc : ∀ s ∈ Ioo a T, s ∉ S → ContinuousAt F s)
    (hle : ∀ s ∈ Ioo a T, s ∉ S → E' s + H s ≤ A s * E s + F s)
    {t : ℝ} (ht : t ∈ Icc a T) :
    E t + (∫ s in a..t, H s) ≤
      Real.exp (∫ s in a..T, A s) * (E a + (∫ s in a..T, F s)) := by
  have hT := ht.1.trans ht.2
  let G := fun x => E x + (∫ s in a..x, H s) + (∫ s in a..T, F s) - (∫ s in a..x, F s)
  have hGc : ContinuousOn G (Icc a T) :=
    ((hE.add (primitive_continuous hT hH)).add continuousOn_const).sub
      (primitive_continuous hT hF)
  have hGl (x : ℝ) (hx : x ∈ Icc a T) : E x + (∫ s in a..x, H s) ≤ G x := by
    dsimp only [G]
    linarith only [prefix_le hx hF hFn]
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc le_rfl ht.2
  have hsub' : Ioo a t ⊆ Ioo a T := Ioo_subset_Ioo le_rfl ht.2
  have h := IntegrableCoefficientGronwall.endpoint_le_exp_integral S ht.1
    (hGc.mono hsub) (f' := fun x => E' x + H x - F x)
    (fun x hx hs => by
      have hx' := hsub' hx
      exact (((hd x hx' hs).add (primitive_deriv hx' hH (hHc x hx' hs))).add_const
        (∫ s in a..T, F s)).sub (primitive_deriv hx' hF (hFc x hx' hs)))
    (hA.mono_set hsub) (fun x hx hs => hAc x (hsub' hx) hs)
    (fun x hx hs => by
      have hx' := hsub' hx
      apply (sub_le_iff_le_add.mpr (hle x hx' hs)).trans
      apply mul_le_mul_of_nonneg_left _ (hAn x)
      exact (le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hx.1.le (fun s _ => hHn s))).trans
          (hGl x (mem_Icc_of_Ioo hx')))
  have hG0 : G a = E a + (∫ s in a..T, F s) := by simp [G]
  rw [hG0] at h
  exact (hGl t ht).trans (h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (prefix_le ht hA hAn))
    (add_nonneg hn (intervalIntegral.integral_nonneg hT (fun s _ => hFn s)))))

/-- The L² difference `Z` is continuous down to the initial time. The fields
need only represent this difference at interior times off the switches. -/
theorem curve_estimate {ν T : ℝ} (hν : 0 < ν) (S : Finset ℝ)
    (u v f g : ℝ → SmoothField) (Z : ℝ → TorusL2)
    (hZ : ContinuousOn Z (Icc 0 T))
    (hz : ∀ s ∈ Ioo 0 T, s ∉ S → Z s = (realize 0 (u s - v s)).val)
    (hd : ∀ s ∈ Ioo 0 T, s ∉ S →
      HasDerivAt (fun x => ‖Z x‖ ^ 2)
        (2 * (inner ℂ (rhs 0 ν (u s) (f s) - rhs 0 ν (v s) (g s)).val (Z s)).re) s)
    (hu : ∀ s ∈ Ioo 0 T, s ∉ S → ∀ p, divergence (u s : Plane → Plane) p = 0)
    (hv : ∀ s ∈ Ioo 0 T, s ∉ S → ∀ p, divergence (v s : Plane → Plane) p = 0)
    (hvi : IntegrableOn (fun s => ‖realize 1 (v s)‖ ^ 2) (Icc 0 T))
    (hwi : IntegrableOn (fun s => ‖realize 1 (u s) - realize 1 (v s)‖ ^ 2) (Icc 0 T))
    (hfi : IntegrableOn
      (fun s => ‖(realize 0 (f s)).val - (realize 0 (g s)).val‖ ^ 2) (Icc 0 T))
    (huc : ∀ s ∈ Ioo 0 T, s ∉ S → ContinuousAt (fun x => realize 1 (u x)) s)
    (hvc : ∀ s ∈ Ioo 0 T, s ∉ S → ContinuousAt (fun x => realize 1 (v x)) s)
    (hfc : ∀ s ∈ Ioo 0 T, s ∉ S →
      ContinuousAt (fun x => (realize 0 (f x)).val - (realize 0 (g x)).val) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Z t‖ ^ 2 + ν / 3 * (∫ s in 0..t, ‖realize 1 (u s) - realize 1 (v s)‖ ^ 2) ≤
      Real.exp ((1 + 2 * ν) * T + rate ν * (∫ s in 0..T, ‖realize 1 (v s)‖ ^ 2)) *
        (‖Z 0‖ ^ 2 + (∫ s in 0..T, ‖(realize 0 (f s)).val - (realize 0 (g s)).val‖ ^ 2)) := by
  have hT := ht.1.trans ht.2
  have hC : IntegrableOn (fun _ : ℝ => 1 + 2 * ν) (Icc 0 T) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hR := rate_nonneg hν
  have h := dissipative_gronwall S (E := fun x => ‖Z x‖ ^ 2) (hZ.norm.pow 2) (sq_nonneg _) hd
    (A := fun s => 1 + 2 * ν + rate ν * ‖realize 1 (v s)‖ ^ 2)
    (H := fun s => ν / 3 * ‖realize 1 (u s) - realize 1 (v s)‖ ^ 2)
    (hC.add (hvi.const_mul (rate ν))) (hwi.const_mul (ν / 3)) hfi
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => sq_nonneg _)
    (fun s hs hm => continuousAt_const.add
      (continuousAt_const.mul ((hvc s hs hm).norm.pow 2)))
    (fun s hs hm => continuousAt_const.mul (((huc s hs hm).sub (hvc s hs hm)).norm.pow 2))
    (fun s hs hm => (hfc s hs hm).norm.pow 2)
    (fun s hs hm => by
      rw [hz s hs hm]
      have he := energy_derivative_bound hν (u s) (v s) (f s) (g s)
        (hu s hs hm) (hv s hs hm)
      rw [map_sub (realize 1), map_sub (realize 0) (f s)] at he
      exact he)
    ht
  have hR' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hvi
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hR'.const_mul (rate ν)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    sub_zero, mul_comm T] at h
  exact h

/-- A stability estimate for actual physical reference solutions. -/
theorem reference_estimate {ν T : ℝ} (hν : 0 < ν) (u v : Reference ν T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(realize 0 (u.state t)).val - (realize 0 (v.state t)).val‖ ^ 2 +
      ν / 3 * (∫ s in 0..t, ‖realize 1 (u.state s) - realize 1 (v.state s)‖ ^ 2) ≤
      Real.exp ((1 + 2 * ν) * T + rate ν * (∫ s in 0..T, ‖realize 1 (v.state s)‖ ^ 2)) *
        (‖(realize 0 (u.state 0)).val - (realize 0 (v.state 0)).val‖ ^ 2 +
          (∫ s in 0..T, ‖(realize 0 (field u.force s)).val -
            (realize 0 (field v.force s)).val‖ ^ 2)) := by
  have hL := (TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous
  have hF : Continuous (fun s =>
      (realize 0 (field u.force s)).val - (realize 0 (field v.force s)).val) :=
    (hL.comp (field_contDiff u.force 0).continuous).sub
      (hL.comp (field_contDiff v.force 0).continuous)
  exact curve_estimate hν ∅ u.state v.state (field u.force) (field v.force)
    (fun s => (realize 0 (u.state s)).val - (realize 0 (v.state s)).val)
    ((hL.comp_continuousOn (u.state_continuousOn 0)).sub
      (hL.comp_continuousOn (v.state_continuousOn 0)))
    (fun _ _ _ => by rw [map_sub]; rfl)
    (fun s hs _ => SmoothForcedStability.differenceEnergy_hasDerivAt
      u.state v.state (field u.force) (field v.force)
      (u.hasDerivAt 0 s (mem_Icc_of_Ioo hs)) (v.hasDerivAt 0 s (mem_Icc_of_Ioo hs)))
    (fun s hs _ => u.divergence s (mem_Icc_of_Ioo hs))
    (fun s hs _ => v.divergence s (mem_Icc_of_Ioo hs))
    (((v.state_continuousOn 1).norm.pow 2).integrableOn_compact isCompact_Icc)
    ((((u.state_continuousOn 1).sub (v.state_continuousOn 1)).norm.pow 2).integrableOn_compact
      isCompact_Icc)
    ((hF.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    (fun s hs _ => u.state_continuousAt 1 (mem_Icc_of_Ioo hs))
    (fun s hs _ => v.state_continuousAt 1 (mem_Icc_of_Ioo hs))
    (fun _ _ _ => hF.continuousAt) ht

end ControlFoundations.ForcedEnergyEstimate
