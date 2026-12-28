module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.TimeEstimate
public import ControlFoundations.TimeDensity
public import ControlFoundations.TimePairing
public import ControlFoundations.SmoothTrajectory
public import FlowAnalysis.PhysicalSobolevLowering

/-!
# Perturbations of time coefficients in a fixed control space

For a fixed controlled trajectory in H^(m+3), sufficiently small L²
perturbations of the scalar coefficients change its terminal value by
arbitrarily little in H^m. The size of the allowed perturbation depends
on the reference trajectory only.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TimeStability

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalActuatorCoefficients PhysicalControlWords PhysicalSobolevLowering
open DerivativeEnergyNorm PhysicalDifferenceEnergy HigherEnergyEvolution

abbrev Plane := ℝ × ℝ

private theorem admissible {T : ℝ} (S : Finset ℝ) {d : ℝ → Fin 2 → ℝ}
    (hd : Continuous d) (hs : tsupport d ⊆ Ioo 0 T) : IsAdmissible T S d := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    hd.continuousOn
  have hb : ∀ t i, |d t i| ≤ max B 0 := by
    intro t i
    by_cases ht : t ∈ Icc 0 T
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans ((hB t ht).trans (le_max_left _ _))
    · have hz : d t = 0 := by
        by_contra h
        exact ht (Ioo_subset_Icc_self (hs (subset_tsupport d h)))
      simp [hz]
  refine ⟨hd.stronglyMeasurable,⟨max B 0, le_max_right _ _, hb⟩,fun _ _ => hd.continuousAt, ?_⟩
  intro i
  apply memLp_top_of_bound ((continuous_apply i).comp hd).aestronglyMeasurable (max B 0)
  exact Eventually.of_forall (fun t => by simpa using hb t i)

/-- Smooth approximation of the control preserves the endpoint up to an
arbitrarily prescribed Hᵐ error. -/
theorem approximate (m : ℕ) (hm : 4 ≤ m) (g : Fin 2 → SmoothField)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (v₀ : SmoothField) (h₀ : ∀ p, divergence (v₀ : Plane → Plane) p = 0)
    {y : Sobolev ((m+3:ℕ) : ℝ)}
    (v : Trajectory (m+3) ν (physicalSpan g) T (realize (m+3) v₀) y)
    (c : ℝ → Fin 2 → ℝ) (hc : IsAdmissible T v.switches c)
    (hv : ∀ t, v.force t = ∑ i, c t i • g i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Sobolev (m : ℝ), ∃ u : Trajectory m ν (physicalSpan g) T (realize m v₀) z,
      ∃ d : ℝ → Fin 2 → ℝ, IsAdmissible T u.switches d ∧
        ContDiff ℝ (⊤ : ℕ∞) d ∧ tsupport d ⊆ Ioo 0 T ∧
        (∀ t, u.force t = ∑ i, d t i • g i) ∧
        ‖z - lowerNat m (m+3) (by omega) y‖ < ε := by
  obtain ⟨M,hb⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    v.state_continuous.continuousOn
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 ⟨le_rfl,hT.le⟩)
  let C := 2 * stabilityRate m M 1 + 1
  have hC : 0 ≤ C := by
    have := stabilityRate_nonneg m hM zero_le_one
    unfold C
    positivity
  let A : (Fin 2 → ℝ) →L[ℝ] Sobolev (m : ℝ) := (synthesis m g).toContinuousLinearMap
  let B := (forcingCoefficient m 1)^2 * ‖A‖^2 + 1
  have hB : 0 < B := by unfold B; positivity
  let δ := min (ε^2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hK : 0 < Real.exp (C*T) * B := by positivity
  obtain ⟨d,hd,hs,hi,hsmall⟩ := TimeDensity.exists_smooth hc (div_pos hδ hK)
  obtain ⟨z,u,hu⟩ := SmoothTrajectory.exists_trajectory m g hν hT v₀ h₀ d hd hs
  refine ⟨z,u,d,admissible _ hd.continuous hs,hd,hs,hu,?_⟩
  let w := trajectory (Nat.le_add_right m 3) v
  let F := fun t => energyNorm m (realize m (u.state t - v.state t)) ^ 2
  have hF : Continuous F := by
    have hvc : Continuous (fun t => realize m (v.state t)) := w.state_continuous
    unfold F
    simp only [map_sub]
    exact ((energyNorm_continuous m).comp (u.state_continuous.sub hvc)).pow 2
  have hF₀ : F 0 = 0 := by
    have hw : realize m (v.state 0) = realize m v₀ := by
      rw [← lowerNat_realize m (m+3) (by omega),v.initial,lowerNat_realize]
    simp only [F,map_sub,u.initial,hw,sub_self,energyNorm_zero,zero_pow (by decide : 2 ≠ 0)]
  let G := fun t => B * ‖d t - c t‖ ^ 2
  let S := u.switches ∪ v.switches
  have hG : ∀ t ∈ Ioo 0 T, t ∉ S → ContinuousAt G t := by
    intro t _ ht
    have hct := hc.2.2.1 t (fun h => ht (Finset.mem_union_right _ h))
    exact continuousAt_const.mul ((hd.continuous.continuousAt.sub hct).norm.pow 2)
  have hforce : ∀ t, (forcingCoefficient m 1)^2 * ‖realize m (u.force t - v.force t)‖^2
      ≤ G t := by
    intro t
    have he : realize m (u.force t - v.force t) = A (d t - c t) := by
      rw [hu,hv,map_sub,map_sub]
      simp only [map_sum, map_smul]
      rfl
    rw [he]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (A.le_opNorm (d t - c t)) 2) (sq_nonneg (forcingCoefficient m 1))
    rw [mul_pow, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  have hsmall' : Real.exp (C*T) * (∫ t in Icc 0 T, G t) < δ := by
    unfold G
    rw [integral_const_mul, ← mul_assoc]
    exact (lt_div_iff₀' hK).mp hsmall
  have ht : F T < δ := by
    refine TimeEstimate.below S hT.le hC (min_le_right _ _) hF hF₀ (hi.const_mul B)
      (fun t => mul_nonneg hB.le (sq_nonneg _)) hG ?_ hsmall'
    intro t ht hs' hdiff
    have hle := norm_realize_le_energyNorm m (u.state t - v.state t)
    have hdiff' : ‖realize m (u.state t - v.state t)‖ ≤ 1 := by
      unfold F at hdiff
      nlinarith
    obtain ⟨r,hr,hbound⟩ := TimePairing.derivative_bound m hm hν.le
      u.state v.state u.force v.force hM (u.state_divergence t) (v.state_divergence t)
      (u.equation t ht (fun h => hs' (Finset.mem_union_left _ h)))
      (w.equation t ht (fun h => hs' (Finset.mem_union_right _ h)))
      (hb t (Ioo_subset_Icc_self ht)) hdiff'
    exact ⟨r,hr,hbound.trans (add_le_add le_rfl (hforce t))⟩
  have hend : energyNorm m (realize m (u.state T - v.state T)) ^ 2 < ε ^ 2 :=
    ht.trans_le (min_le_left _ _)
  rw [← u.terminal,← v.terminal,lowerNat_realize,← map_sub]
  exact lt_of_le_of_lt (norm_realize_le_energyNorm _ _) (by nlinarith)

end ControlFoundations.TimeStability
