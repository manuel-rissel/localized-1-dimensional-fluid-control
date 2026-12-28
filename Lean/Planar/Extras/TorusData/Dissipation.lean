module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.OrderOneEstimate
public import ControlFoundations.ForcedHighBounds

/-!
# Integrated differences of smooth periodic solutions

Keep the strictly positive viscous term in the equation for the difference.
The interaction can always be estimated with one factor in the next
space-time norm. At order one this uses the two endpoint product estimates.
-/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set MeasureTheory RealSmoothSobolev TorusSobolev TorusFourier
open TorusSmooth SmoothSobolev SobolevLens PhysicalStress PhysicalForcedReference
open PhysicalControlReachability (rhs)
open PhysicalDriftLipschitz (stokes)
open PeriodicSobolev PhysicalHighBootstrap HigherEnergyEvolution
open BoundedDerivative HigherEnergySobolevBridge FourierSobolevEnergy
open SobolevDerivativeBounds PhysicalQuadratic PhysicalSobolevLowering
open ControlFoundations ControlFoundations.ForcedHighCauchy
open ControlFoundations.ForcedHighBounds (diffusion diffusion_pos)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 400000

variable {ν T b B r : ℝ}

private def productCost (j : ℕ) :=
  if j = 1 then Planar.Periodic.OrderOne.productBound else convectionBound j

private theorem residual_small {j : ℕ} (hj : 1 ≤ j) (u v f g : SmoothField)
    (hr : ‖realize j u - realize j v‖ ≤ r) :
    ‖realize (j-1) (ForcedHighCauchy.residual u v f g)‖ ^ 2 ≤
      2 * ‖realize (j-1) f - realize (j-1) g‖ ^ 2 +
      4 * (productCost j * r) ^ 2 * (‖realize (j+1) u‖ ^ 2 + ‖realize (j+1) v‖ ^ 2) := by
  have hi : ‖realize (j-1) (interaction u v)‖ ≤
      productCost j * (‖realize (j+1) u‖ + ‖realize (j+1) v‖) * r := by
    rw [← map_sub] at hr
    by_cases he : j = 1
    · subst j
      exact (Planar.Periodic.OrderOne.interaction_bound u v).trans
        (mul_le_mul_of_nonneg_left hr (mul_nonneg Planar.Periodic.OrderOne.productBound_nonneg
          (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    have hl (w : SmoothField) : ‖realize j w‖ ≤ ‖realize (j+1) w‖ := by
      have h := lowerNat_norm_le j (j+1) (by omega) (realize (j+1) w)
      rwa [lowerNat_realize j (j+1) _ w] at h
    rw [productCost, ite_eq_right he]
    exact (interaction_bound j (by omega) u v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hl u) (hl v)) (convectionBound_nonneg j))
        hr (norm_nonneg _) (mul_nonneg (convectionBound_nonneg j)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  rw [ForcedHighCauchy.residual, map_sub, map_sub]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
    (le_refl ‖realize (j-1) f - realize (j-1) g‖) hi)) 2
  linarith only [h, sq_nonneg (‖realize (j-1) f - realize (j-1) g‖ -
    productCost j * (‖realize (j+1) u‖ + ‖realize (j+1) v‖) * r),
    sq_nonneg (productCost j * (‖realize (j+1) u‖ - ‖realize (j+1) v‖) * r)]

/-- The Stokes equation for the difference, with convection included in its drive. -/
private theorem difference_derivative (j : ℕ) (u v : Reference ν T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let w := fun s => u.state s - v.state s
    let F := ForcedHighCauchy.residual (u.state t) (v.state t) (field u.force t) (field v.force t)
    HasDerivAt (fun s => energy j (w s))
      (2 * forcePairing j (w t) F - 2 * ν * dissipation j (w t)) t := by
  intro w F
  let d := rhs j ν (u.state t) (field u.force t) - rhs j ν (v.state t) (field v.force t)
  have hd : HasDerivAt (fun s => realize j (w s)) d t := by
    simpa only [w, map_sub, Pi.sub_def] using (u.hasDerivAt j t ht).sub (v.hasDerivAt j t ht)
  have hw : ∀ p, divergence (w t : (ℝ × ℝ) → ℝ × ℝ) p = 0 := by
    intro p
    rw [show w t = u.state t - v.state t from rfl, ShiftedRemainderFromFree.divergence_sub,
      u.divergence t ht, v.divergence t ht, sub_zero]
  have he : d = rhs j ν (w t) F + selfConvection j (w t) (smooth _) (periodic _) := by
    change d = projection (j : ℝ) (realize j F) - ν • stokes j (w t) -
      selfConvection j (w t) (smooth _) (periodic _) + _
    rw [sub_add_cancel]
    exact residual_equation j ν _ _ _ _
  have h := derivativeEnergy_hasDerivAt j
    (fun s => ofPeriodicPlanar (w s) (smooth _) (periodic _))
    (fun a => multiDerivative j a d) t
    (fun a => hasDerivAt_derivativeField_of_planarSobolev j a
      (fun s => (w s : (ℝ × ℝ) → ℝ × ℝ)) (fun _ => smooth _) (fun _ => periodic _) hd)
  simp only [he, map_add, multiDerivative_selfConvection, inner_add_left, Complex.add_re,
    Finset.sum_add_distrib, mul_add] at h
  change HasDerivAt (fun s => energy j (w s))
    (energyRate j ν (w t) F + 2 * nonlinearPairing j (w t)) t at h
  rw [energyRate_eq _ _ _ _ hw] at h
  convert h using 1
  ring

private def kappa (j : ℕ) (ν : ℝ) := derivativeEnergyConstant j / ν

private theorem kappa_nonneg (j : ℕ) (hν : 0 < ν) : 0 ≤ kappa j ν :=
  div_nonneg (derivativeEnergyConstant_nonneg _) hν.le

private theorem difference_bound {j : ℕ} (hj : 1 ≤ j) (hν : 0 < ν)
    (u v f g : SmoothField) (hr : ‖realize j u - realize j v‖ ≤ r) :
    let w := u - v
    let F := ForcedHighCauchy.residual u v f g
    2 * forcePairing j w F - 2 * ν * dissipation j w +
      diffusion j ν * ‖realize (j+1) u - realize (j+1) v‖ ^ 2 ≤
      (2*ν) * energy j w + kappa j ν * (2 * ‖realize (j-1) f - realize (j-1) g‖ ^ 2 +
        4 * (productCost j * r) ^ 2 * (‖realize (j+1) u‖ ^ 2 + ‖realize (j+1) v‖ ^ 2)) := by
  intro w F
  have hd := mul_le_mul_of_nonneg_left (next_norm_sq_le j w) (diffusion_pos j hν).le
  rw [← mul_assoc, diffusion, div_mul_cancel₀ _
    (DissipationSobolevBridge.coercivityConstant_pos j).ne'] at hd
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (residual_small hj u v f g hr) (kappa_nonneg j hν)))
  rw [← map_sub]
  change 2 * forcePairing j w F - 2 * ν * dissipation j w + diffusion j ν *
    ‖realize (j+1) w‖ ^ 2 ≤ 2*ν * energy j w + kappa j ν * ‖realize (j-1) F‖ ^ 2
  unfold kappa diffusion
  linarith only [hd, ForcedStability.force_absorption j hν w F,
    mul_nonneg hν.le (add_nonneg (energy_nonneg j w) (dissipation_nonneg j w))]

private def budget (j : ℕ) (ν b T B r : ℝ) :=
  Real.exp ((T-b) * (2*ν)) *
    (derivativeEnergyConstant j * r^2 +
      kappa j ν * (2*r + 4 * (productCost j * r)^2 * (B+B)))

/-- The uniform error and the squared integral of the force error can be
bounded by the same radius. The resulting dissipation budget vanishes at zero. -/
private theorem integrated_difference {j : ℕ} (hj : 1 ≤ j) (hν : 0 < ν)
    (hb : b ∈ Icc 0 T) (u v : Reference ν T)
    (hu : (∫ s in Icc b T, ‖realize (j+1) (u.state s)‖ ^ 2) ≤ B)
    (hv : (∫ s in Icc b T, ‖realize (j+1) (v.state s)‖ ^ 2) ≤ B)
    (hr : ∀ t ∈ Icc b T, ‖realize j (u.state t) - realize j (v.state t)‖ ≤ r)
    (hf : (∫ s in Icc 0 T, forceDiff j u v s) ≤ r) :
    diffusion j ν * (∫ t in Icc b T, ‖realize (j+1) (u.state t) -
      realize (j+1) (v.state t)‖ ^ 2) ≤ budget j ν b T B r := by
  let w := fun s => u.state s - v.state s
  let F := fun s => ForcedHighCauchy.residual (u.state s) (v.state s) (field u.force s) (field v.force s)
  let P := 4 * (productCost j * r)^2
  let U := fun s => ‖realize (j+1) (u.state s)‖ ^ 2
  let V := fun s => ‖realize (j+1) (v.state s)‖ ^ 2
  let W := fun s => ‖realize (j+1) (u.state s) - realize (j+1) (v.state s)‖ ^ 2
  have hs : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb.1
  have hc : ContinuousOn (fun s => energy j (w s)) (Icc b T) :=
    fun s h => (difference_derivative j u v (hs h)).continuousAt.continuousWithinAt
  have hU : ContinuousOn U (Icc b T) := (((u.state_continuousOn (j+1)).norm.pow 2).mono hs)
  have hV : ContinuousOn V (Icc b T) := (((v.state_continuousOn (j+1)).norm.pow 2).mono hs)
  have hW : ContinuousOn W (Icc b T) :=
    ((((u.state_continuousOn (j+1)).sub (v.state_continuousOn (j+1))).norm.pow 2).mono hs)
  have hD := (diffusion_pos j hν).le
  have hK := kappa_nonneg j hν
  have hP : 0 ≤ P := mul_nonneg (by norm_num) (sq_nonneg _)
  have hFc : Continuous (forceDiff j u v) :=
    (((field_contDiff u.force (j-1)).continuous.sub
      (field_contDiff v.force (j-1)).continuous).norm.pow 2)
  have hG : ContinuousOn (fun s => 2 * forceDiff j u v s + P * (U s + V s)) (Icc b T) :=
    (continuousOn_const.mul hFc.continuousOn).add (continuousOn_const.mul (hU.add hV))
  have h := ForcedEnergyEstimate.dissipative_gronwall (∅ : Finset ℝ)
    (E' := fun s => 2 * forcePairing j (w s) (F s) - 2 * ν * dissipation j (w s))
    (A := fun _ => 2*ν) (H := fun s => diffusion j ν * W s)
    (F := fun s => kappa j ν * (2 * forceDiff j u v s + P * (U s + V s)))
    hc (energy_nonneg _ _) (fun _ ht _ => difference_derivative j u v (hs (mem_Icc_of_Ioo ht)))
    continuous_const.integrableOn_Icc
    ((hW.integrableOn_compact isCompact_Icc).const_mul _)
    ((hG.integrableOn_compact isCompact_Icc).const_mul _)
    (fun _ => mul_nonneg zero_le_two hν.le) (fun _ => mul_nonneg hD (sq_nonneg _))
    (fun _ => mul_nonneg hK (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_nonneg hP (add_nonneg (sq_nonneg _) (sq_nonneg _)))))
    (fun _ _ _ => continuousAt_const)
    (fun s ht _ => continuousAt_const.mul (((u.state_continuousAt (j+1) (hs (mem_Icc_of_Ioo ht))).sub
      (v.state_continuousAt (j+1) (hs (mem_Icc_of_Ioo ht)))).norm.pow 2))
    (fun s ht _ => continuousAt_const.mul (hG.continuousAt (Icc_mem_nhds ht.1 ht.2)))
    (fun s ht _ => difference_bound hj hν _ _ (field u.force s) (field v.force s)
      (hr s (mem_Icc_of_Ioo ht))) (right_mem_Icc.mpr hb.2)
  have hi := hU.intervalIntegrable_of_Icc (μ := volume) hb.2
  have hk := hV.intervalIntegrable_of_Icc (μ := volume) hb.2
  have hl := hFc.intervalIntegrable b T (μ := volume)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hl.const_mul 2) ((hi.add hk).const_mul P),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi hk] at h
  simp only [intervalIntegral.integral_of_le hb.2, ← integral_Icc_eq_integral_Ioc] at h
  have hf' : (∫ s in Icc b T, forceDiff j u v s) ≤ r :=
    (setIntegral_mono_set hFc.integrableOn_Icc (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hs)).trans hf
  have hi₀ := hr b (left_mem_Icc.mpr hb.2)
  rw [← map_sub] at hi₀
  have hE : energy j (w b) ≤ derivativeEnergyConstant j * r^2 :=
    (derivative_energy_le_norm_sq j (ofPeriodicPlanar (w b) (smooth _) (periodic _))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi₀ 2)
        (derivativeEnergyConstant_nonneg _))
  exact ((le_add_of_nonneg_left (energy_nonneg _ _)).trans h).trans
    (mul_le_mul_of_nonneg_left (add_le_add hE (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hf' zero_le_two)
        (mul_le_mul_of_nonneg_left (add_le_add hu hv) hP)) hK)) (Real.exp_pos _).le)

/-- Uniform Cauchy convergence at order `j` and convergence of the drives
at order `j-1` imply integrated Cauchy convergence at order `j+1`. -/
theorem dissipation_cauchy {j : ℕ} {ν b T B : ℝ}
    (hj : 1 ≤ j) (hν : 0 < ν) (hb : b ∈ Icc 0 T) (v : ℕ → Reference ν T)
    (hB : ∀ n, (∀ t ∈ Icc b T, ‖realize j ((v n).state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc b T, ‖realize (j+1) ((v n).state s)‖ ^ 2) ≤ B)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ t ∈ Icc b T,
      ‖realize j ((v n).state t) - realize j ((v k).state t)‖ < ε)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc (0:ℝ) T, ‖realize (j-1) (field (v n).force s) -
        realize (j-1) (field (v k).force s)‖ ^ 2) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ s in Icc b T, ‖realize (j+1) ((v n).state s) -
        realize (j+1) ((v k).state s)‖ ^ 2) < ε := by
  intro ε hε
  have hc : Continuous (budget j ν b T B) := by unfold budget; fun_prop
  have h0 : budget j ν b T B 0 < diffusion j ν * ε := by
    simpa [budget] using mul_pos (diffusion_pos j hν) hε
  have hn : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), budget j ν b T B r < diffusion j ν * ε :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds h0))
  obtain ⟨r,hr,hsmall⟩ := (eventually_mem_nhdsWithin.and hn).exists
  obtain ⟨N,hN⟩ := hu r hr
  obtain ⟨K,hK⟩ := hf r hr
  refine ⟨max N K, ?_⟩
  intro n hn' k hk'
  have he := hN n ((le_max_left _ _).trans hn') k ((le_max_left _ _).trans hk')
  have hg := hK n ((le_max_right _ _).trans hn') k ((le_max_right _ _).trans hk')
  exact (mul_lt_mul_iff_right₀ (diffusion_pos j hν)).mp
    ((integrated_difference hj hν hb (v n) (v k) (hB n).2 (hB k).2
      (fun t ht => (he t ht).le) hg.le).trans_lt hsmall)

end Planar.Extras.TorusData
