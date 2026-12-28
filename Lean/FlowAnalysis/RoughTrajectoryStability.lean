module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizingFreeUniqueness

@[expose] public section

/-!
# Quantitative L2 stability from rough initial data

The same-force comparison retains the nonzero initial error and uses the
actual integral of the already derived gradient-energy coefficient. For
zero forcing, the energy balance bounds this integral purely in terms of
the comparison initial L2 energy, viscosity, and elapsed time.
-/

noncomputable section

namespace FlowAnalysis.RoughTrajectoryStability

open Set MeasureTheory RealSmoothSobolev TorusSobolev
open RoughPhysicalTrajectories PhysicalTrajectoryUniqueness RoughTrajectoryUniqueness
open RoughEnergyBalance

attribute [local irreducible] TorusSobolev.HasOrder

section Trajectory

variable {r s ν T : ℝ} {E F : Submodule ℝ SmoothField}
  {x x' : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r} {z : Sobolev s}
  (w : Trajectory r ν E T x y) (v : Trajectory s ν F T x' z)

/-- The full quantitative same-force estimate. There is no bound on the
comparison field's higher-order norm near the rough initial endpoint. -/
theorem energy_le_exp_integral (hν : 0 < ν) (horder : 1 ≤ s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hf : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches → w.force t = v.force t) :
    differenceEnergy w v b ≤
      Real.exp (∫ t in a..b, coefficient ν (v.smoothState t)) * differenceEnergy w v a := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  apply IntegrableCoefficientGronwall.endpoint_le_exp_integral (w.switches ∪ v.switches) hab
    (differenceEnergy_continuous w v).continuousOn
    (fun t ht hs => differenceEnergy_hasDerivAt w v
      ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩ hs)
    ((coefficient_integrableOn v hν).mono_set hsub)
    (fun t ht hs => coefficient_continuousAt v hν horder
      ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
      (fun h => hs (Finset.mem_union_right _ h)))
  exact fun t ht hs => RoughTrajectoryUniqueness.differenceEnergyDerivative_le w v hν
    (lt_of_le_of_lt ha ht.1) (hf t ht hs)

/-- The exponent is precisely affine in the actual dissipated gradient
energy, with the viscosity dependence displayed explicitly. -/
theorem coefficient_integral_eq (hν : 0 < ν) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in a..b, coefficient ν (v.smoothState t)) =
      (16 * LadyzhenskayaEnergyComparison.constant / ν) *
        (∫ t in a..b, dissipation v t) + 2 * ν * (b - a) := by
  have hi : IntervalIntegrable (dissipation v) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((dissipation_integrableOn v hν).mono_set (Icc_subset_Icc ha hb))
  change (∫ t in a..b, 2 * (8 * LadyzhenskayaEnergyComparison.constant * dissipation v t / ν + ν)) = _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi.const_mul _).div_const ν) intervalIntegrable_const,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem dissipation_integral_le_of_zero_force (hν : 0 < ν)
    (hf : ∀ t, v.force t = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ q in (0 : ℝ)..t, dissipation v q) ≤ ‖x'.val‖ ^ 2 / (2 * ν) := by
  have hp : power v = 0 := by
    funext q
    unfold power
    rw [hf q, map_zero]
    change 2 * (inner ℂ (0 : TorusFourier.TorusL2) (v.state q).val).re = 0
    simp only [inner_zero_left, Complex.zero_re, mul_zero]
  have h := energy_balance v hν.le ht
  rw [hp] at h
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero] at h
  apply (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr
  have he : 0 ≤ energy v t := sq_nonneg _
  nlinarith only [h, he]

theorem coefficient_integral_le_of_zero_force (hν : 0 < ν)
    (hf : ∀ t, v.force t = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ q in (0 : ℝ)..t, coefficient ν (v.smoothState q)) ≤
      8 * LadyzhenskayaEnergyComparison.constant * ‖x'.val‖ ^ 2 / ν ^ 2 + 2 * ν * t := by
  rw [coefficient_integral_eq v hν le_rfl ht.1 ht.2, sub_zero]
  have hC : 0 ≤ 16 * LadyzhenskayaEnergyComparison.constant / ν :=
    div_nonneg (mul_nonneg (by norm_num) LadyzhenskayaEnergyComparison.constant_nonneg) hν.le
  calc
    _ ≤ (16 * LadyzhenskayaEnergyComparison.constant / ν) * (‖x'.val‖ ^ 2 / (2 * ν)) +
        2 * ν * t := add_le_add
      (mul_le_mul_of_nonneg_left (dissipation_integral_le_of_zero_force v hν hf ht) hC) le_rfl
    _ = _ := by field_simp [hν.ne']; ring

/-- For free trajectories the growth factor depends only on the reference
initial L2 energy. This is uniform along bounded smooth approximations of
rough initial data. -/
theorem free_energy_le (hν : 0 < ν) (horder : 1 ≤ s)
    (hwf : ∀ t, w.force t = 0) (hvf : ∀ t, v.force t = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    differenceEnergy w v t ≤
      Real.exp (8 * LadyzhenskayaEnergyComparison.constant * ‖x'.val‖ ^ 2 / ν ^ 2 +
        2 * ν * t) * ‖x.val - x'.val‖ ^ 2 := by
  have h := energy_le_exp_integral w v hν horder le_rfl ht.1 ht.2
    (fun q _ _ => by rw [hwf q, hvf q])
  have hzero : differenceEnergy w v 0 = ‖x.val - x'.val‖ ^ 2 := by
    rw [differenceEnergy, w.initial, v.initial]
  rw [hzero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (coefficient_integral_le_of_zero_force v hν hvf ht)) (sq_nonneg _))

end Trajectory

end FlowAnalysis.RoughTrajectoryStability
