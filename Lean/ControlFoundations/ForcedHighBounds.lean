module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedStability
public import ControlFoundations.ForcedEnstrophy
public import FlowAnalysis.AveragedEnergyStart

/-!
# Higher regularity with square-integrable physical forcing

At order k the nonlinear coefficient uses the integral of the squared H^k
norm obtained at order k−1. Half a viscosity factor pays for the force in
H^(k−1), and the remaining dissipation provides the next integral estimate.
The same argument can start at a point chosen by averaging after any
positive delay.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedHighBounds

open FlowAnalysis RealSmoothSobolev PhysicalForcedReference Set MeasureTheory
open PhysicalHighBootstrap SobolevDerivativeBounds HigherEnergyEvolution
open FourierSobolevEnergy SobolevLens PhysicalSobolevLowering PhysicalStress
open ForcedStability

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

abbrev Plane := ℝ × ℝ

def diffusion (m : ℕ) (ν : ℝ) : ℝ :=
  (ν/2) / DissipationSobolevBridge.coercivityConstant m

def cost (m : ℕ) (ν : ℝ) : ℝ :=
  derivativeEnergyConstant m / (ν/2)

theorem diffusion_pos (m : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 < diffusion m ν :=
  div_pos (half_pos hν) (DissipationSobolevBridge.coercivityConstant_pos m)

theorem cost_nonneg (m : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 ≤ cost m ν :=
  div_nonneg (derivativeEnergyConstant_nonneg _) (half_pos hν).le

private theorem self_bound (m : ℕ) (hm : 2 ≤ m) {ν : ℝ} (hν : 0 < ν)
    (w : SmoothField) (hw : ∀ p, divergence (w : Plane → Plane) p = 0) :
    2 * |nonlinearPairing m w| ≤ ν * dissipation m w +
      (selfRate m ν + selfRate m ν * ‖realize m w‖^2) * energy m w := by
  unfold selfRate
  split
  next he =>
    subst m
    refine (h2_nonlinear_absorption hν w hw).trans ?_
    apply add_le_add le_rfl (mul_le_mul_of_nonneg_right _ (energy_nonneg _ _))
    nlinarith only [h2Coefficient_nonneg hν, mul_nonneg hν.le (sq_nonneg ‖realize 2 w‖)]
  next he =>
    refine (high_nonlinear_bound m (by omega) w hw).trans ?_
    apply le_add_of_nonneg_of_le (mul_nonneg hν.le (dissipation_nonneg _ _))
    apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
    nlinarith only [highCoefficient_nonneg m,
      mul_nonneg (highCoefficient_nonneg m) (sq_nonneg ‖realize m w‖)]

/-- The forcing and nonlinear estimates leave a positive coefficient
multiplying the next Sobolev norm, including its constant mode. -/
theorem derivative_bound (m : ℕ) (hm : 2 ≤ m) {ν : ℝ} (hν : 0 < ν)
    (w f : SmoothField) (hw : ∀ p, divergence (w : Plane → Plane) p = 0) :
    energyRate m ν w f + diffusion m ν * ‖realize (m+1) w‖ ^ 2 ≤
      (ν + selfRate m ν + selfRate m ν * ‖realize m w‖ ^ 2) * energy m w +
        cost m ν * ‖realize (m-1) f‖ ^ 2 := by
  have hd := mul_le_mul_of_nonneg_left (next_norm_sq_le m w) (diffusion_pos m hν).le
  rw [← mul_assoc, diffusion, div_mul_cancel₀ _
    (DissipationSobolevBridge.coercivityConstant_pos m).ne'] at hd
  rw [energyRate_eq m ν w f hw]
  unfold diffusion cost
  linarith only [hd, self_bound m hm hν w hw,
    force_absorption m (half_pos hν) w f, neg_le_abs (nonlinearPairing m w)]

/-- Integrated bound on an arbitrary final subinterval. -/
theorem integrated (m : ℕ) (hm : 2 ≤ m) {ν a T : ℝ} (hν : 0 < ν)
    (ha : a ∈ Icc 0 T) (v : Reference ν T) {t : ℝ} (ht : t ∈ Icc a T) :
    energy m (v.state t) + diffusion m ν *
      (∫ s in Icc a t, ‖realize (m+1) (v.state s)‖ ^ 2) ≤
      Real.exp ((T-a) * (ν + selfRate m ν) +
        selfRate m ν * ∫ s in Icc a T, ‖realize m (v.state s)‖ ^ 2) *
      (energy m (v.state a) +
        cost m ν * ∫ s in Icc a T, ‖realize (m-1) (field v.force s)‖ ^ 2) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have he (s : ℝ) (hs : s ∈ Icc a T) := energy_hasDerivAt m ν v.state (field v.force s) s
    (v.hasDerivAt m s (hsub hs))
  have hEc : ContinuousOn (fun s => energy m (v.state s)) (Icc a T) :=
    fun s hs => (he s hs).continuousAt.continuousWithinAt
  have hc (k : ℕ) : ContinuousOn (fun s => ‖realize k (v.state s)‖ ^ 2) (Icc a T) := ((v.state_continuousOn k).mono hsub).norm.pow 2
  have hf : Continuous (fun s => ‖realize (m-1) (field v.force s)‖ ^ 2) := (field_contDiff v.force (m-1)).continuous.norm.pow 2
  have hA := selfRate_nonneg m hν
  have hD := (diffusion_pos m hν).le
  have hF := cost_nonneg m hν
  have h := ForcedEnergyEstimate.dissipative_gronwall (∅ : Finset ℝ)
    (E' := fun s => energyRate m ν (v.state s) (field v.force s))
    (A := fun s => ν + selfRate m ν + selfRate m ν * ‖realize m (v.state s)‖ ^ 2)
    (H := fun s => diffusion m ν * ‖realize (m+1) (v.state s)‖ ^ 2)
    (F := fun s => cost m ν * ‖realize (m-1) (field v.force s)‖ ^ 2)
    hEc (energy_nonneg _ _) (fun s hs _ => he s (Ioo_subset_Icc_self hs))
    ((continuousOn_const.add (continuousOn_const.mul (hc m))).integrableOn_compact isCompact_Icc)
    ((hc (m+1)).integrableOn_compact isCompact_Icc |>.const_mul (diffusion m ν))
    (hf.integrableOn_Icc.const_mul (cost m ν))
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (fun s hs _ => continuousAt_const.add (continuousAt_const.mul
      ((v.state_continuousAt m (hsub (Ioo_subset_Icc_self hs))).norm.pow 2)))
    (fun s hs _ => continuousAt_const.mul
      ((v.state_continuousAt (m+1) (hsub (Ioo_subset_Icc_self hs))).norm.pow 2))
    (fun _ _ _ => continuousAt_const.mul hf.continuousAt)
    (fun s hs _ => derivative_bound m hm hν _ _ (v.divergence s (hsub (Ioo_subset_Icc_self hs)))) ht
  have hi := (hc m).intervalIntegrable_of_Icc (μ := volume) ha.2
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul (selfRate m ν)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul] at h
  simpa only [intervalIntegral.integral_of_le ha.2, intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc] using h

/-- One regularity step from an integral bound at the current order. -/
theorem step (m : ℕ) (hm : 2 ≤ m) {ν T : ℝ} (hν : 0 < ν) (M F J : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize m (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize (m-1) (field v.force s)‖ ^ 2) ≤ F →
      (∫ s in Icc a T, ‖realize m (v.state s)‖ ^ 2) ≤ J →
      (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B := by
  let K := Real.exp (T * (ν + selfRate m ν) + selfRate m ν * J) *
    (derivativeEnergyConstant m * M + cost m ν * F)
  refine ⟨max 0 (max (energyScale m * K) (K / diffusion m ν)), le_max_left _ _, ?_⟩
  intro v a ha hv hf hj
  have hA := selfRate_nonneg m hν
  have hD := diffusion_pos m hν
  have hF := cost_nonneg m hν
  have hstart : energy m (v.state a) ≤ derivativeEnergyConstant m * M :=
    (derivative_energy_le_norm_sq m (ofPeriodicPlanar (v.state a) (smooth _) (periodic _))).trans
      (mul_le_mul_of_nonneg_left hv (derivativeEnergyConstant_nonneg _))
  have hbound (t : ℝ) (ht : t ∈ Icc a T) :
      energy m (v.state t) + diffusion m ν *
        (∫ s in Icc a t, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ K := by
    refine (integrated m hm hν ha v ht).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_right (sub_le_self _ ha.1) (add_nonneg hν.le hA))
      (mul_le_mul_of_nonneg_left hj hA)))
      (add_le_add hstart (mul_le_mul_of_nonneg_left hf hF))
      (add_nonneg (energy_nonneg _ _) (mul_nonneg hF (integral_nonneg (fun _ => sq_nonneg _))))
      (Real.exp_pos _).le
  constructor
  · intro t ht
    apply le_max_of_le_right
    apply le_max_of_le_left
    refine (norm_sq_le_energy m (v.state t)).trans (mul_le_mul_of_nonneg_left ?_ (energyScale_nonneg _))
    exact (le_add_of_nonneg_right (mul_nonneg hD.le (integral_nonneg (fun _ => sq_nonneg _)))).trans
      (hbound t ht)
  · apply le_max_of_le_right
    apply le_max_of_le_right
    rw [le_div_iff₀ hD, mul_comm]
    exact (le_add_of_nonneg_left (energy_nonneg m _)).trans (hbound T (right_mem_Icc.mpr ha.2))

private theorem realize_le {m n : ℕ} (hmn : m ≤ n) (w : SmoothField) :
    ‖realize m w‖ ^ 2 ≤ ‖realize n w‖ ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [lowerNat_realize] using lowerNat_norm_le m n hmn (realize n w)

private theorem force_le {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ} (v : Reference ν T) (a : ℝ) :
    (∫ s in Icc a T, ‖realize m (field v.force s)‖ ^ 2) ≤
      ∫ s in Icc a T, ‖realize n (field v.force s)‖ ^ 2 := by
  have hi (k : ℕ) : IntegrableOn (fun s => ‖realize k (field v.force s)‖ ^ 2) (Icc a T) :=
    ((field_contDiff v.force k).continuous.norm.pow 2).integrableOn_Icc
  exact setIntegral_mono_on (hi m) (hi n) measurableSet_Icc (fun _ _ => realize_le hmn _)

private theorem tail_le {a b T : ℝ} {w : ℝ → SmoothField} {k : ℕ}
    (hab : a ≤ b) (hc : ContinuousOn (fun s => realize k (w s)) (Icc a T)) :
    (∫ s in Icc b T, ‖realize k (w s)‖ ^ 2) ≤ ∫ s in Icc a T, ‖realize k (w s)‖ ^ 2 := by
  have hi : IntegrableOn (fun s => ‖realize k (w s)‖ ^ 2) (Icc a T) :=
    (hc.norm.pow 2).integrableOn_compact isCompact_Icc
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (Icc_subset_Icc_left hab))

/-- Selection of an initial time removes dependence on the order-m trace. -/
theorem delayed_step (m : ℕ) (hm : 2 ≤ m) {ν T : ℝ} (hν : 0 < ν)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (F J : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Reference ν T,
      (∫ s in Icc 0 T, ‖realize (m-1) (field v.force s)‖ ^ 2) ≤ F →
      (∫ s in Icc a T, ‖realize m (v.state s)‖ ^ 2) ≤ J →
      (∀ t ∈ Icc b T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc b T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B := by
  obtain ⟨B,hB,h⟩ := step m hm (T := T) hν (J / (b-a)) F J
  refine ⟨B,hB,?_⟩
  intro v hf hj
  have hc := (v.state_continuousOn m).mono (Icc_subset_Icc_left ha)
  have hi : (∫ s in a..T, ‖realize m (v.state s)‖ ^ 2) ≤ J := by
    rwa [intervalIntegral.integral_of_le (hab.le.trans hb), ← integral_Icc_eq_integral_Ioc]
  obtain ⟨s,hs,hsmall⟩ := AveragedEnergyStart.exists_early_controlled_value hab hb
    (E := fun s => ‖realize m (v.state s)‖ ^ 2) (hc.norm.pow 2)
    (fun _ _ => sq_nonneg _) hi
  have hs₀ := ha.trans hs.1
  obtain ⟨hsup, hint⟩ := h v s ⟨hs₀, hs.2.trans hb⟩ hsmall
    ((tail_le hs₀ (field_contDiff v.force (m-1)).continuous.continuousOn).trans hf)
    ((tail_le hs.1 hc).trans hj)
  exact ⟨fun t ht => hsup t (Icc_subset_Icc_left hs.2 ht),
    (tail_le hs.2 ((v.state_continuousOn (m+1)).mono (Icc_subset_Icc_left hs₀))).trans hint⟩

/-- Uniform control at every order for smooth initial traces. -/
theorem high_bounds (m : ℕ) (hm : 1 ≤ m) {ν T : ℝ} (hν : 0 < ν)
    (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize m (v.state a)‖ ^ 2 ≤ M →
      (∫ s in Icc a T, ‖realize (m-1) (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B := by
  induction m, hm using Nat.le_induction with
  | base => exact ForcedEnstrophy.h1_bounds hν M F
  | succ k hk ih =>
    obtain ⟨J,_,hJ⟩ := ih
    obtain ⟨B,hB,h⟩ := step (k+1) (by omega) (T := T) hν M F J
    refine ⟨B,hB,?_⟩
    intro v a ha hv hf
    exact h v a ha hv hf (hJ v a ha ((realize_le (Nat.le_succ k) _).trans hv)
      ((force_le (m := k-1) (n := k+1-1) (by omega) v a).trans hf)).2

/-- After a positive delay only the initial L² norm is required. -/
theorem delayed_high_bounds (m : ℕ) (hm : 1 ≤ m) {ν T : ℝ} (hν : 0 < ν)
    {a : ℝ} (ha : a ∈ Ioc 0 T) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Reference ν T,
      ‖realize 0 (v.state 0)‖ ^ 2 ≤ M →
      (∫ s in Icc 0 T, ‖realize (m-1) (field v.force s)‖ ^ 2) ≤ F →
      (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
      (∫ s in Icc a T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B := by
  induction m, hm using Nat.le_induction generalizing a with
  | base => exact ForcedEnstrophy.delayed_h1_bounds hν (ha.1.trans_le ha.2) ha M F
  | succ k hk ih =>
    have hhalf := half_lt_self ha.1
    obtain ⟨J,_,hJ⟩ := ih ⟨half_pos ha.1, hhalf.le.trans ha.2⟩
    obtain ⟨B,hB,h⟩ := delayed_step (k+1) (by omega) hν (half_pos ha.1).le hhalf ha.2 F J
    refine ⟨B,hB,?_⟩
    intro v hv hf
    exact h v hf (hJ v hv ((force_le (m := k-1) (n := k+1-1) (by omega) v 0).trans hf)).2

end ControlFoundations.ForcedHighBounds
