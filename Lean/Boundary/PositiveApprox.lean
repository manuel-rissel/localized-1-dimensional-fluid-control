module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth truncations of the positive part

Integrate a smooth step from zero. Locating its transition between
1/(n+1) and 2/(n+1) keeps the primitive zero near the origin and
selects zero as the limiting derivative there.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Filter Set MeasureTheory
open scoped Topology ContDiff

def positiveStep (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * x - 1)

private theorem step_smooth (n : ℕ) : ContDiff ℝ ∞ (positiveStep n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

def positiveApprox (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, positiveStep n t

private theorem step_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (positiveApprox n) (positiveStep n x) x := by
  have hc := (step_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem positiveApprox_smooth (n : ℕ) : ContDiff ℝ ∞ (positiveApprox n) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (step_derivative n x).differentiableAt,?_⟩
  rw [show deriv (positiveApprox n) = positiveStep n from funext fun x => (step_derivative n x).deriv]
  exact step_smooth n

theorem positiveApprox_zero (n : ℕ) : positiveApprox n 0 = 0 := by simp [positiveApprox]

theorem positiveApprox_cutoff (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ≤ ε, positiveApprox n x = 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨1 / (n + 1 : ℝ),by positivity,?_⟩
  intro x hx
  have he : positiveApprox n x = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have h := ht.2.trans (max_le (by positivity) hx)
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀' hn).mp h))
  simp [he]

theorem positiveApprox_deriv (n : ℕ) (x : ℝ) :
    deriv (positiveApprox n) x ∈ Icc (0:ℝ) 1 := by
  rw [(step_derivative n x).deriv]
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem positiveApprox_lipschitz (n : ℕ) : LipschitzWith 1 (positiveApprox n) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((positiveApprox_smooth n).differentiable (by simp))
  intro x
  obtain ⟨h₁,h₂⟩ := positiveApprox_deriv n x
  rw [← NNReal.coe_le_coe,NNReal.coe_one]
  exact (Real.norm_of_nonneg h₁).trans_le h₂

private theorem step_limit (x : ℝ) :
    Tendsto (fun n => positiveStep n x) atTop (𝓝 (if 0 < x then (1:ℝ) else 0)) := by
  split_ifs with hx
  · have h : Tendsto (fun n : ℕ => (n : ℝ) * x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (eventually_ge_atTop 2)] with n hn
    exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hx)).trans zero_le_one))).symm

theorem positiveApprox_deriv_tendsto (x : ℝ) :
    Tendsto (fun n => deriv (positiveApprox n) x) atTop (𝓝 (if 0 < x then (1:ℝ) else 0)) := by
  simp only [(step_derivative _ _).deriv]
  exact step_limit x

theorem positiveApprox_tendsto (x : ℝ) :
    Tendsto (fun n => positiveApprox n x) atTop (𝓝 (max x 0)) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    obtain ⟨ε,hε,he⟩ := positiveApprox_cutoff n
    exact (he x (hx.trans hε.le)).symm
  have h : Tendsto (fun n => positiveApprox n x) atTop (𝓝 (∫ _ in (0:ℝ)..x, (1:ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := positiveStep) (fun _ => 1)
    · exact Eventually.of_forall fun n => (step_smooth n).continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_
      exact (Real.norm_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
        (Real.smoothTransition.le_one _)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hx] at ht
      simpa only [ite_eq_left ht.1] using step_limit t
  simpa [max_eq_left hx] using h

end LocalizedBoundary
