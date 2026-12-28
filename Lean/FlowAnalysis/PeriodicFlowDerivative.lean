module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PeriodicFlowVariational

@[expose] public section

/-!
# Identification of the variational family with the actual spatial derivative

A global quadratic Taylor bound for the periodic field and Grönwall's
comparison theorem bound the difference between a nonlinear trajectory
increment and the actual variational solution by a constant times the square
of the initial increment. This proves spatial Fréchet differentiability.
-/

noncomputable section

namespace FlowAnalysis.PeriodicFlowDerivative

open Set Filter Metric PeriodicForwardFlow PeriodicFlowVariational
open scoped Topology NNReal

abbrev Plane := ℝ × ℝ

theorem trajectory_increment_bound (Z : Field) {σ u T : ℝ}
    (hσ : |σ| ≤ 1) (hu : u ∈ Icc 0 T) (x y : Plane) :
    ‖flow Z (σ * u) y - flow Z (σ * u) x‖ ≤
      ‖y - x‖ * Real.exp ((lipschitzConstant Z : ℝ) * T) := by
  have ht : |σ * u| ≤ T := by
    rw [abs_mul, abs_of_nonneg hu.1]
    calc |σ| * u ≤ 1 * u := mul_le_mul_of_nonneg_right hσ hu.1
         _ ≤ T := by simpa using hu.2
  apply (show ‖flow Z (σ * u) y - flow Z (σ * u) x‖ ≤
      ‖y - x‖ * Real.exp ((lipschitzConstant Z : ℝ) * |σ * u|) by
    simpa only [dist_eq_norm] using flow_dist_le Z (σ * u) y x).trans
  gcongr

def errorCoefficient (Z : Field) (T : ℝ) : ℝ :=
  (derivativeLipschitzConstant Z : ℝ) * Real.exp ((lipschitzConstant Z : ℝ) * T) ^ 2 /
    ((lipschitzConstant Z : ℝ) + 1) *
      (Real.exp (((lipschitzConstant Z : ℝ) + 1) * T) - 1)

theorem errorCoefficient_nonneg (Z : Field) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ errorCoefficient Z T := by
  have he : 1 ≤ Real.exp (((lipschitzConstant Z : ℝ) + 1) * T) :=
    Real.one_le_exp_iff.mpr (by positivity)
  unfold errorCoefficient
  exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (sub_nonneg.mpr he)

theorem variational_error_scaled (Z : Field) (σ T : ℝ)
    (hσ : |σ| ≤ 1) (hT : 0 ≤ T) (x y : Plane) :
    ‖flow Z (σ * T) y - flow Z (σ * T) x - variational Z (σ * T) x (y - x)‖ ≤
      errorCoefficient Z T * ‖y - x‖ ^ 2 := by
  let K : ℝ≥0 := lipschitzConstant Z + 1
  let ε : ℝ := (derivativeLipschitzConstant Z : ℝ) *
    (‖y - x‖ * Real.exp ((lipschitzConstant Z : ℝ) * T)) ^ 2
  let α : ℝ → Plane := fun u => flow Z (σ * u) y - flow Z (σ * u) x
  let β : ℝ → Plane := fun u => variational Z (σ * u) x (y - x)
  let v : ℝ → Plane → Plane := fun u z => σ • fderiv ℝ Z.value (flow Z (σ * u) x) z
  let α' : ℝ → Plane := fun u =>
    σ • (Z.value (flow Z (σ * u) y) - Z.value (flow Z (σ * u) x))
  have hα (u : ℝ) : HasDerivAt α (α' u) u := by
    simpa only [α, α', Function.comp_def, mul_one, smul_sub] using
      ((flow_hasDerivAt Z (σ * u) y).scomp u ((hasDerivAt_id u).const_mul σ)).fun_sub
        ((flow_hasDerivAt Z (σ * u) x).scomp u ((hasDerivAt_id u).const_mul σ))
  have hβ (u : ℝ) : HasDerivAt β (v u (β u)) u := by
    simpa only [β, v, Function.comp_def, mul_one] using
      (variational_apply_hasDerivAt Z (σ * u) x (y - x)).scomp u
        ((hasDerivAt_id u).const_mul σ)
  have hv (u : ℝ) : LipschitzWith K (v u) := by
    have hnorm : ‖σ • fderiv ℝ Z.value (flow Z (σ * u) x)‖ ≤ (K : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |σ| * ‖fderiv ℝ Z.value (flow Z (σ * u) x)‖ ≤
          1 * (lipschitzConstant Z : ℝ) :=
            mul_le_mul hσ (derivative_norm_le Z _) (norm_nonneg _) zero_le_one
           _ ≤ (K : ℝ) := by simp only [K, NNReal.coe_add, NNReal.coe_one, one_mul]; linarith
    exact (σ • fderiv ℝ Z.value (flow Z (σ * u) x)).lipschitzWith.weaken
      (by exact_mod_cast hnorm)
  have herr (u : ℝ) (hu : u ∈ Ico 0 T) : dist (α' u) (v u (α u)) ≤ ε := by
    have hq := quadratic_remainder Z (flow Z (σ * u) x) (flow Z (σ * u) y)
    have hd := trajectory_increment_bound Z hσ (Ico_subset_Icc_self hu) x y
    rw [dist_eq_norm]
    change ‖σ • (Z.value (flow Z (σ * u) y) - Z.value (flow Z (σ * u) x)) -
      σ • fderiv ℝ Z.value (flow Z (σ * u) x)
        (flow Z (σ * u) y - flow Z (σ * u) x)‖ ≤ ε
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ 1 * ((derivativeLipschitzConstant Z : ℝ) *
          ‖flow Z (σ * u) y - flow Z (σ * u) x‖ ^ 2) :=
        mul_le_mul hσ hq (norm_nonneg _) zero_le_one
      _ ≤ ε := by dsimp [ε]; simp only [one_mul]; gcongr
  have h := dist_le_of_approx_trajectories_ODE hv
    (HasDerivAt.continuousOn (fun u _ => hα u))
    (fun u _ => (hα u).hasDerivWithinAt) herr
    (HasDerivAt.continuousOn (fun u _ => hβ u))
    (fun u _ => (hβ u).hasDerivWithinAt)
    (εg := 0) (fun _ _ => by simp only [dist_self, le_refl])
    (δ := 0) (a := 0) (b := T)
    (by simp only [α, β, mul_zero, flow_zero, variational_zero,
      ContinuousLinearEquiv.refl_apply, dist_self, le_refl]) T ⟨hT, le_rfl⟩
  have hK : (K : ℝ) ≠ 0 := by dsimp [K]; positivity
  simp only [add_zero, sub_zero, gronwallBound_of_K_ne_0 hK, zero_mul, zero_add] at h
  change dist (α T) (β T) ≤ ε / (K : ℝ) * (Real.exp ((K : ℝ) * T) - 1) at h
  rw [dist_eq_norm] at h
  change ‖flow Z (σ * T) y - flow Z (σ * T) x - variational Z (σ * T) x (y - x)‖ ≤ _ at h
  apply h.trans_eq
  dsimp [ε, K, errorCoefficient]
  ring

theorem variational_error (Z : Field) (t : ℝ) (x y : Plane) :
    ‖flow Z t y - flow Z t x - variational Z t x (y - x)‖ ≤
      errorCoefficient Z |t| * ‖y - x‖ ^ 2 := by
  by_cases ht : 0 ≤ t
  · simpa only [one_mul, abs_of_nonneg ht] using
      variational_error_scaled Z 1 t (by norm_num) ht x y
  · have hn : 0 ≤ -t := by linarith
    simpa only [neg_one_mul, neg_neg, abs_of_neg (lt_of_not_ge ht)] using
      variational_error_scaled Z (-1) (-t) (by norm_num) hn x y

theorem flow_hasFDerivAt_space (Z : Field) (t : ℝ) (x : Plane) :
    HasFDerivAt (flow Z t) (variational Z t x : Plane →L[ℝ] Plane) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc := errorCoefficient_nonneg Z (abs_nonneg t)
  have hδ : 0 < ε / (errorCoefficient Z |t| + 1) := div_pos hε (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) hδ] with h hh
  have hnorm : ‖h‖ < ε / (errorCoefficient Z |t| + 1) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hsmall : (errorCoefficient Z |t| + 1) * ‖h‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ (by linarith)).mp hnorm
  have he := variational_error Z t x (x + h)
  simp only [add_sub_cancel_left] at he
  apply he.trans
  nlinarith [norm_nonneg h, mul_nonneg hc (norm_nonneg h)]

end FlowAnalysis.PeriodicFlowDerivative

end
